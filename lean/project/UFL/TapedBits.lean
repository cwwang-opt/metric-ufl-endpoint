import UFL.ScoreTape

/-! Adaptive conditional expectation with explicit copying and writable
    storage for both counterfactual branches. Scores consume the rational
    fields returned from each materialized, binary-addressed tape. -/
namespace UFL.TapedBits
open UFL.BitTapeStore UFL.BinaryChooser UFL.BinaryDecisions UFL.RunHeights
open UFL.ArrayChooser UFL.RatHeight UFL.ScoreBits UFL.Controller UFL.WordStore

structure Frame (N b : ℕ) where
  bits : Bits N b
  stored : Stored bits.array b

def copyFee (N b : ℕ) := 2*(N*(2*(b+1)+1+1))

def dup (x : Frame N b) : Frame N b × ℕ :=
  let r := copy x.stored.tape
  (⟨x.bits,⟨r.1,(congrArg Prod.fst (copy_spec _)).trans x.stored.correct⟩⟩,r.2)

theorem dup_cost (x : Frame N b) : (dup x).2 ≤ copyFee N b := by
  have h := wire_bound (repr x.bits.array b) (2*(b+1)+1) (fun w hw ↦ by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw; exact (RationalStorage.width _ _).le)
  simpa only [dup,copy_spec,x.stored.correct,BitTapeStore.repr,List.length_ofFn,copyFee] using Nat.mul_le_mul_left 2 h

structure Trial (v : Bits N b) (i : Fin N) (a : Bool) where
  frame : Frame N b
  old : ℚ
  ticks : ℕ
  same : frame.bits.array=(v.set i a).array
  oldValue : old=read v.array i
  bounded : ticks ≤ (N+1)*charge N b

@[noinline] def trial (x : Frame N b) (i : Fin N) (a : Bool) : Trial x.bits i a :=
  let rep := x.bits.set i a
  let put := write x.bits x.stored i (DeRand.bitVal a)
  let scan := reread rep put.stored
  let stored : Stored scan.bits.array b := ⟨put.stored.tape,put.stored.correct.trans
    (congrArg (fun y ↦ wire (repr y b)) scan.correct.symm)⟩
  ⟨⟨scan.bits,stored⟩,put.old,put.ticks+scan.ticks,scan.correct,put.correct,by
    have h := Nat.add_le_add put.limited scan.limited
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_comm] using h⟩

def phaseFee (N J u : ℕ) := copyFee N (2*u+1)+2*((N+1)*charge N (2*u+1))+2*ScoreTape.lookupFee N J u

structure Move (N b : ℕ) where
  frame : Frame N b
  binary : ℕ
  tapeTicks : ℕ

private theorem score_b (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) (z : Option (Fin N))
    (v : Frame N (2*u+1)) : Fits (ScoreTape.price p u M hp hN z v.bits v.stored).value (BinaryChooser.width M J u) := by
  rw [(ScoreTape.price p u M hp hN z v.bits v.stored).correct]
  exact fits_mono (score_fits p u M hp hN z _ v.bits.bounded) (by unfold BinaryChooser.width; omega)

structure Pick (N b : ℕ) where
  taken : Bool
  frame : Frame N b
  binary : ℕ
  tapeTicks : ℕ

@[noinline] def step (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) (z : Option (Fin N))
    (x : Frame N (2*u+1)) (i : Fin N) : Pick N (2*u+1) :=
  let other := dup x
  let a := trial x i false
  let c := trial other.1 i true
  let av := ScoreTape.price p u M hp hN z a.frame.bits a.frame.stored
  let cv := ScoreTape.price p u M hp hN z c.frame.bits c.frame.stored
  have ho : Fits a.old (BinaryChooser.width M J u) := by
    rw [a.oldValue]; exact fits_mono (x.bits.bounded _) (by unfold BinaryChooser.width; omega)
  let test := bitTest (BinaryChooser.width M J u) a.old av.value cv.value ho
    (score_b p u M hp hN z a.frame) (score_b p u M hp hN z c.frame)
  ⟨test.value,if test.value then c.frame else a.frame,av.binary+cv.binary+test.cells,other.2+a.ticks+c.ticks+av.ticks+cv.ticks⟩

theorem step_spec (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) (z : Option (Fin N))
    (x : Frame N (2*u+1)) (i : Fin N) :
    let r := step p u M hp hN z x i
    r.taken=(chooseBit p u M hp hN z i x.bits).value ∧
      r.frame.bits.array=(x.bits.set i r.taken).array ∧
      r.binary ≤ bitBudget N J M u ∧ r.tapeTicks ≤ phaseFee N J u := by
  let other := dup x
  let a := trial x i false
  let c := trial other.1 i true
  let av := ScoreTape.price p u M hp hN z a.frame.bits a.frame.stored
  let cv := ScoreTape.price p u M hp hN z c.frame.bits c.frame.stored
  have ho : Fits a.old (BinaryChooser.width M J u) := by rw [a.oldValue]; exact fits_mono (x.bits.bounded _) (by unfold BinaryChooser.width; omega)
  let test := bitTest (BinaryChooser.width M J u) a.old av.value cv.value ho
    (score_b p u M hp hN z a.frame) (score_b p u M hp hN z c.frame)
  have asame := a.same
  have csame : c.frame.bits.array=(x.bits.set i true).array := c.same
  have hb : test.value=(chooseBit p u M hp hN z i x.bits).value := by
    rw [test.correct,(chooseBit p u M hp hN z i x.bits).correct,a.oldValue,av.correct,cv.correct,asame,csame]
    simp [idealBit,Bits.set,read_set,DeRand.bitVal]
  have hs : (if test.value then c.frame else a.frame).bits.array=(x.bits.set i test.value).array := by
    cases hx : test.value <;> simp only [hx,Bool.false_eq_true,↓reduceIte] <;> first | exact asame | exact csame
  have arithmetic : av.binary+cv.binary+test.cells ≤ bitBudget N J M u := by
    have h₁ := av.binary_le
    have h₂ := cv.binary_le
    have h₃ := test.limited
    unfold bitBudget; omega
  have memory : (dup x).2+a.ticks+c.ticks+av.ticks+cv.ticks ≤ phaseFee N J u := by
    have h₁ := dup_cost x
    have h₂ := a.bounded
    have h₃ := c.bounded
    have h₄ := av.ticks_le
    have h₅ := cv.ticks_le
    unfold phaseFee; omega
  exact ⟨hb,hs,arithmetic,memory⟩

def go (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) (z : Option (Fin N)) :
    List (Fin N) → Frame N (2*u+1) → Move N (2*u+1)
  | [],x => ⟨x,0,0⟩
  | i::is,x =>
    let one := step p u M hp hN z x i
    let rest := go p u M hp hN z is one.frame
    ⟨rest.frame,one.binary+rest.binary,one.tapeTicks+rest.tapeTicks⟩

theorem run (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) (z : Option (Fin N))
    (is : List (Fin N)) (x : Frame N (2*u+1)) :
    let out := go p u M hp hN z is x
    out.frame.bits.array=(fixBits (p.source z).value is x.bits.array).1 ∧
      out.frame.stored.tape=wire (repr out.frame.bits.array (2*u+1)) ∧
      out.binary ≤ is.length*bitBudget N J M u ∧ out.tapeTicks ≤ is.length*phaseFee N J u := by
  induction is generalizing x with
  | nil => exact ⟨rfl,x.stored.correct,Nat.zero_le _,Nat.zero_le _⟩
  | cons i is ih =>
    let a := step p u M hp hN z x i
    let t := go p u M hp hN z is a.frame
    have ha := step_spec p u M hp hN z x i
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih a.frame
    refine ⟨?_,h₂,?_,?_⟩
    · change t.frame.bits.array=_
      rw [h₁,ha.2.1,ha.1,(chooseBit p u M hp hN z i x.bits).correct]
      rfl
    · change a.binary+t.binary ≤ _
      simpa only [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm] using Nat.add_le_add ha.2.2.1 h₃
    · change a.tapeTicks+t.tapeTicks ≤ _
      simpa only [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm] using Nat.add_le_add ha.2.2.2 h₄

end UFL.TapedBits
