import UFL.BinaryDecisions

/-! The physical pivot and all conditional bits are obtained from binary score
    evaluators. The mathematical controller occurs only in proof fields. -/
namespace UFL.BinaryChooser
open UFL.Controller UFL.ScoreBits UFL.RatHeight UFL.RationalTreeCost UFL.RationalSetupCost
open UFL.BinaryDecisions UFL.RunHeights UFL.ArrayChooser

def prepBudget (N J u : ℕ) := N*RationalWork.allowance (u+1)+J*(RationalWork.allowance (u+1)+N*leafAllowance u)
def scoreBudget (N J M u : ℕ) := 2*prepBudget N J u+StepCounts.scoreCost N J N*
  RationalWork.allowance (PhysicalOperands.objectiveWidth M J u+1)
def weightBudget (N u : ℕ) := 3*RationalWork.allowance (7*(N+u+1)+1)
def vectorBudget (N u : ℕ) := N*RationalWork.allowance (u+1)
def width (M J u : ℕ) := scoreBits M J u+M+2*u+3
def pivotBudget (N J M u : ℕ) := 2*(weightBudget N u+vectorBudget N u+scoreBudget N J M u)+
  3*RationalWork.allowance (width M J u+1)
def bitBudget (N J M u : ℕ) := 2*scoreBudget N J M u+5*RationalWork.allowance (width M J u+1)
def choiceBudget (N J M u : ℕ) := N*pivotBudget N J M u+vectorBudget N u+N*bitBudget N J M u

private def weightTerm (p : Data N J) (z : Option (Fin N)) : Scalar := match z with
  | none => .idle N p.s p.g | some _ => .product p.s p.g

def weight (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) :
    Result (p.probability z) (weightBudget N u) :=
  let t := weightTerm p z
  let b := N+u
  have hs := fits_mono hp.s (show u ≤ b by dsimp [b]; omega)
  have hg := fits_mono hp.g (show u ≤ b by dsimp [b]; omega)
  have hn : Fits (N:ℚ) b := nat_fits _ _ ((show N ≤ b by dsimp [b]; omega).trans (Nat.le_of_lt Nat.lt_two_pow_self))
  have hh : ScoreOperands.Leaves b t.tree := by
    cases z with | none => exact ⟨one_b _,hn,hs,hg⟩ | some _ => exact ⟨hs,hg⟩
  let out := RationalTreeCost.execute (7*(b+1)) t.tree (scalar_height t b hh)
  let ht := scalar_execution t b hh
  ⟨out.value,out.cells,ht.1.trans (by cases z <;> rfl),ht.2⟩

def residual (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) (i : Fin N) :
    Result (p.remaining z i) (RationalWork.allowance (u+1)) :=
  match z with
  | none => ⟨1,0,rfl,Nat.zero_le _⟩
  | some h =>
    let x := RationalPrimitives.sub (u+1) 1 (p.q h i)
    let hx := RationalPrimitives.subtraction (u+1) 1 (p.q h i) (strict_fits (one_b u)) (strict_fits (hp.q h i))
    ⟨x.pack hx.1,x.cells,RationalWork.Fields.pack_eq _ hx.1,hx.2⟩

structure Bits (N w : ℕ) where
  array : _root_.Vector ℚ N
  bounded : ∀ i, Fits (read array i) w

def Bits.set (v : Bits N w) (i : Fin N) (a : Bool) : Bits N w :=
  ⟨v.array.set i.val (DeRand.bitVal a),by
    rw [read_set]; intro j; by_cases hj : j=i
    · subst j; cases a <;> simp [DeRand.setAt,DeRand.bitVal] <;> first | apply zero_b | apply one_b
    · simpa [DeRand.setAt,hj] using v.bounded j⟩

structure Initial (p : Data N J) (z : Option (Fin N)) (u : ℕ) where
  bits : Bits N (2*u+1)
  cells : ℕ
  correct : read bits.array=p.remaining z
  limited : cells ≤ vectorBudget N u

@[noinline] def residualSnapshot (tab : _root_.Vector (ℚ × ℕ) N) : _root_.Vector ℚ N × ℕ :=
  (_root_.Vector.ofFn (fun i : Fin N ↦ tab[i.val].1),∑ i : Fin N, tab[i.val].2)

@[noinline] def initial (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) : Initial p z u :=
  let table := _root_.Vector.ofFn (fun i ↦ let x := residual p u hp z i; (x.value,x.cells))
  let snapshot := residualSnapshot table
  let v := snapshot.1
  have he : read v=p.remaining z := by funext i; simp [v,snapshot,residualSnapshot,table,ArrayChooser.read,(residual p u hp z i).correct]
  let cost := snapshot.2
  have hl : cost ≤ vectorBudget N u := by
    calc
      cost ≤ ∑ _i : Fin N, RationalWork.allowance (u+1) := by
        change (∑ i : Fin N, table[i.val].2) ≤ _
        exact Finset.sum_le_sum fun i _ ↦ by simpa [table] using (residual p u hp z i).limited
      _ = _ := by simp [vectorBudget]
  ⟨⟨v,by rw [he]; exact remaining_fits p u hp z⟩,cost,he,hl⟩

/-- Two preparations are charged because the value and the preparation counter
    each traverse the input rows. This avoids relying on sharing across calls. -/
@[noinline] def score (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) (z : Option (Fin N))
    (v : Bits N (2*u+1)) : Result ((p.source z).value (read v.array)) (scoreBudget N J M u) :=
  let out := preparedScore p u M hp hN z (read v.array) v.bounded
  let c := dataCells p u hp z
  have h := prepared_score_spec p u M hp hN z (read v.array) v.bounded
  have hc : c ≤ prepBudget N J u := (prepared_source p u hp z).2.2
  ⟨out.value,2*c+out.cells,h.1,by
    have hcost := h.2; change c+out.cells ≤ prepBudget N J u+_ at hcost
    unfold scoreBudget; omega⟩

private theorem score_width (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M)
    (z : Option (Fin N)) (v : Bits N (2*u+1)) : Fits (score p u M hp hN z v).value (width M J u) := by
  rw [(score p u M hp hN z v).correct]
  exact fits_mono (score_fits p u M hp hN z _ v.bounded) (by unfold width; omega)

private theorem weight_width (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M)
    (z : Option (Fin N)) : Fits (weight p u hp z).value (width M J u) := by
  rw [(weight p u hp z).correct]
  have h : Fits (p.s*p.g) (2*u) := by simpa [two_mul] using mul_fits hp.s hp.g
  have hn := nat_fits N N (Nat.le_of_lt Nat.lt_two_pow_self)
  cases z with
  | none => exact fits_mono (sub_fits fits_one (mul_fits hn h)) (by unfold width; omega)
  | some _ => exact fits_mono h (by unfold width; omega)

def duel (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) (a c : Option (Fin N)) :
    Result (p.improve a c) (pivotBudget N J M u) :=
  let pa := weight p u hp a
  let pc := weight p u hp c
  let va := initial p u hp a
  let vc := initial p u hp c
  let ya := score p u M hp hN a va.bits
  let yc := score p u M hp hN c vc.bits
  let z := pivotTest (width M J u) pa.value pc.value ya.value yc.value (weight_width p u M hp hN a)
    (weight_width p u M hp hN c) (score_width p u M hp hN a _) (score_width p u M hp hN c _)
  ⟨if z.value then c else a,pa.cells+pc.cells+va.cells+vc.cells+ya.cells+yc.cells+z.cells,by
    rw [z.correct,pa.correct,pc.correct,ya.correct,yc.correct,va.correct,vc.correct]; simp [Data.improve,Data.score],
    by have := pa.limited; have := pc.limited; have := va.limited; have := vc.limited
       have := ya.limited; have := yc.limited; have := z.limited; unfold pivotBudget; omega⟩

def pivots (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) (a : Option (Fin N)) :
    (xs : List (Fin N)) → Result (xs.foldl (fun z i ↦ p.improve z (some i)) a) (xs.length*pivotBudget N J M u)
  | [] => ⟨a,0,rfl,Nat.zero_le _⟩
  | i::xs =>
    let x := duel p u M hp hN a (some i)
    let t := pivots p u M hp hN x.value xs
    ⟨t.value,x.cells+t.cells,by rw [t.correct,x.correct]; rfl,
      by simpa [Nat.add_mul,Nat.add_comm] using Nat.add_le_add x.limited t.limited⟩

def idealBit (G : DeRand.Vector N → ℚ) (v : _root_.Vector ℚ N) (i : Fin N) :=
  DeRand.selectBool (read v i) (G (DeRand.setAt (read v) i 0)) (G (DeRand.setAt (read v) i 1))

@[noinline] def chooseBit (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) (z : Option (Fin N))
    (i : Fin N) (v : Bits N (2*u+1)) : Result (idealBit (p.source z).value v.array i) (bitBudget N J M u) :=
    let va := v.set i false
    let vc := v.set i true
    let ya := score p u M hp hN z va
    let yc := score p u M hp hN z vc
    let w := width M J u
    let test := bitTest w (read v.array i) ya.value yc.value
      (fits_mono (v.bounded i) (by unfold w width; omega)) (score_width p u M hp hN _ va) (score_width p u M hp hN _ vc)
    ⟨test.value,ya.cells+yc.cells+test.cells,by
      rw [test.correct,ya.correct,yc.correct]; simp [idealBit,va,vc,Bits.set,read_set,DeRand.bitVal],
      by have := ya.limited; have := yc.limited; have htt := test.limited; dsimp only [w] at htt; unfold bitBudget; omega⟩

def bits (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) (z : Option (Fin N)) :
    List (Fin N) → Bits N (2*u+1) → _root_.Vector ℚ N × ℕ
  | [],v => (v.array,0)
  | i::xs,v =>
    let a := chooseBit p u M hp hN z i v
    let t := bits p u M hp hN z xs (v.set i a.value)
    (t.1,a.cells+t.2)

theorem bits_spec (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) (z : Option (Fin N))
    (xs : List (Fin N)) (v : Bits N (2*u+1)) :
    (bits p u M hp hN z xs v).1=(fixBits (p.source z).value xs v.array).1 ∧
      (bits p u M hp hN z xs v).2 ≤ xs.length*bitBudget N J M u := by
  induction xs generalizing v with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons i xs ih =>
    let a := chooseBit p u M hp hN z i v
    obtain ⟨he,hc⟩ := ih (v.set i a.value)
    constructor
    · change (bits p u M hp hN z xs (v.set i a.value)).1=_
      rw [he]; change (fixBits _ xs (v.array.set i.val (DeRand.bitVal a.value))).1=_
      rw [a.correct]; rfl
    · simpa only [bits,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm] using Nat.add_le_add a.limited hc

@[noinline] def choose (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) : ArrayChooser.Selection N :=
  let z := pivots p u M hp hN none (List.finRange N)
  let v := initial p u hp z.value
  let r := bits p u M hp hN z.value (List.finRange N) v.bits
  ⟨z.value,r.1,z.cells+v.cells+r.2⟩

theorem choose_spec (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) :
    (choose p u M hp hN).view=p.choose ∧ (choose p u M hp hN).calls ≤ choiceBudget N J M u := by
  let z := pivots p u M hp hN none (List.finRange N)
  let v := initial p u hp z.value
  let r := bits p u M hp hN z.value (List.finRange N) v.bits
  have hr := bits_spec p u M hp hN z.value (List.finRange N) v.bits
  have hz : z.value=p.pivot := z.correct
  refine ⟨?_,?_⟩
  · change (z.value,read r.1)=p.choose
    rw [hr.1,(fix_spec _ _ _).1,v.correct,hz]; rfl
  · change z.cells+v.cells+r.2 ≤ _
    have za := z.limited; have ra := hr.2
    simp only [List.length_finRange] at za ra
    exact Nat.add_le_add (Nat.add_le_add za v.limited) ra

end UFL.BinaryChooser
