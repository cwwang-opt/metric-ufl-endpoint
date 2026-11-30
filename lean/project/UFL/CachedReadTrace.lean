import UFL.PhaseSupplier
import UFL.TapeReads

/-! Actual residual-matrix sweeps and tracker queries over the rounding cache. -/
namespace UFL.CachedReadTrace
open UFL.WordStore UFL.BinaryWords

def rationalWord (u : ℕ) (q : ℚ) : Word :=
  decide (q.num < 0) :: (encode (u+1) q.num.natAbs ++ encode (u+1) q.den)

theorem raw_fields (u : ℕ) (q : ℚ) (hq : ScoreBits.Fits q u) :
    val (encode (u+1) q.num.natAbs)=q.num.natAbs ∧ val (encode (u+1) q.den)=q.den :=
  ⟨encode_val _ _ (RationalTreeCost.strict_fits hq).1,encode_val _ _ (RationalTreeCost.strict_fits hq).2⟩

def sweep (c : PhaseSupplier.Backing N J) (u : ℕ) (h : Fin N) :=
  let q := fun k : Fin (N*N) ↦ let zh := finProdFinEquiv.symm k; rationalWord u (c.view.q zh.2 zh.1)
  let ids := (List.finRange N).map (fun i ↦ finProdFinEquiv (i,h))
  runBinary (ids.map address) (wire (List.ofFn q))

theorem residual_reads (c : PhaseSupplier.Backing N J) (u : ℕ) (h : Fin N) :
    let M := N*N
    let W := 2*(u+1)+1
    (sweep c u h).answers=(List.finRange N).map (fun i ↦ rationalWord u (c.view.q h i)) ∧
    (sweep c u h).ticks ≤ N*((M*(3*M+3)+1)+(4*(M*(W+1))+2*W+1)) := by
  let q := fun k : Fin (N*N) ↦ let zh := finProdFinEquiv.symm k; rationalWord u (c.view.q zh.2 zh.1)
  let ids := (List.finRange N).map (fun i ↦ finProdFinEquiv (i,h))
  have hq (i : Fin (N*N)) : (q i).length ≤ 2*(u+1)+1 := by simp [q,rationalWord]; omega
  have hc := reads ids q _ hq
  exact ⟨by simpa only [sweep,ids,q,List.map_map,Function.comp_def,Equiv.symm_apply_apply] using hc.1,
    by simpa [sweep,ids,q] using hc.2.2⟩

theorem initial_sweep (c : PhaseSupplier.Backing N J) (u : ℕ) (h : Fin N) (hp : RunHeights.Bounded c.view u) :
    let init := BinaryChooser.initial c.view u hp (some h)
    (sweep c u h).answers=(List.finRange N).map (fun i ↦ rationalWord u (c.view.q h i)) ∧
    (∀ i, ArrayChooser.read init.bits.array i=1-c.view.q h i ∧
      val (encode (u+1) (c.view.q h i).num.natAbs)=(c.view.q h i).num.natAbs ∧
      val (encode (u+1) (c.view.q h i).den)=(c.view.q h i).den) := by
  refine ⟨(residual_reads c u h).1,fun i ↦ ?_⟩
  exact ⟨congrFun (BinaryChooser.initial c.view u hp (some h)).correct i,raw_fields u _ (hp.q h i)⟩

/-- Emit the two positive residual selections for each actual duel, followed by
    the final choice whose residual array initializes the bit loop. -/
def plan (next : Option (Fin N) → Fin N → Option (Fin N)) :
    List (Fin N) → Option (Fin N) → List (Fin N) × Option (Fin N)
  | [],z => (z.toList,z)
  | i::is,z => let tail := plan next is (next z i); (z.toList++i::tail.1,tail.2)

theorem plan_spec (next : Option (Fin N) → Fin N → Option (Fin N)) (xs : List (Fin N)) (z : Option (Fin N)) :
    (plan next xs z).2=xs.foldl next z ∧ (plan next xs z).1.length ≤ 2*xs.length+1 := by
  induction xs generalizing z with
  | nil => cases z <;> simp [plan]
  | cons i xs ih =>
    obtain ⟨he,hb⟩ := ih (next z i)
    refine ⟨he,?_⟩
    cases z <;> simp only [plan,List.length_append,List.length_cons,Option.toList_some,Option.toList_none,
      List.length_singleton,List.length_nil] <;> omega

def tournament (c : PhaseSupplier.Backing N J) (u M : ℕ) (hp : RunHeights.Bounded c.view u) (hN : N ≤ M) :=
  plan (fun z i ↦ (BinaryChooser.duel c.view u M hp hN z (some i)).value) (List.finRange N) none

theorem tournament_spec (c : PhaseSupplier.Backing N J) (u M : ℕ) (hp : RunHeights.Bounded c.view u)
    (hN : N ≤ M) :
    (tournament c u M hp hN).2=(BinaryChooser.choose c.view u M hp hN).pivot ∧
    (tournament c u M hp hN).1.length ≤ 2*N+1 := by
  let next := fun z i ↦ (BinaryChooser.duel c.view u M hp hN z (some i)).value
  have rule : next=(fun z i ↦ c.view.improve z (some i)) := funext (fun z ↦ funext (fun i ↦ (BinaryChooser.duel _ _ _ _ _ _ _).correct))
  have h := plan_spec next (List.finRange N) none
  have chosen := congrArg Prod.fst (BinaryChooser.choose_spec c.view u M hp hN).1
  exact ⟨by change (plan next _ none).2=_; rw [h.1,rule]; exact chosen.symm,
    by simpa [tournament,next] using h.2⟩

def addresses (hs : List (Fin N)) := hs.flatMap (fun h ↦ (List.finRange N).map (fun i ↦ finProdFinEquiv (i,h)))

theorem address_count (hs : List (Fin N)) : (addresses hs).length=hs.length*N := by
  induction hs with
  | nil => simp [addresses]
  | cons h hs ih => simp only [addresses,List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,
      List.length_cons,Nat.add_mul,Nat.one_mul] at *; omega

theorem phase_residuals (c : PhaseSupplier.Backing N J) (u M : ℕ) (hp : RunHeights.Bounded c.view u)
    (hN : N ≤ M) :
    let hs := (tournament c u M hp hN).1
    let q := fun k : Fin (N*N) ↦ let z := finProdFinEquiv.symm k; rationalWord u (c.view.q z.2 z.1)
    let cap := N*N
    let W := 2*(u+1)+1
    let out := runBinary ((addresses hs).map address) (wire (List.ofFn q))
    out.answers=hs.flatMap (fun h ↦ (List.finRange N).map (fun i ↦ rationalWord u (c.view.q h i))) ∧
    out.finalTape=wire (List.ofFn q) ∧
    out.ticks ≤ ((2*N+1)*N)*((cap*(3*cap+3)+1)+(4*(cap*(W+1))+2*W+1)) := by
  let hs := (tournament c u M hp hN).1
  let q := fun k : Fin (N*N) ↦ let z := finProdFinEquiv.symm k; rationalWord u (c.view.q z.2 z.1)
  have h := reads (addresses hs) q (2*(u+1)+1) (fun i ↦ by simp [q,rationalWord]; omega)
  have hlen : (addresses hs).length ≤ (2*N+1)*N := (address_count hs).trans_le
    (Nat.mul_le_mul_right _ (tournament_spec c u M hp hN).2)
  exact ⟨by simpa only [addresses,q,List.map_flatMap,List.map_map,Function.comp_def,Equiv.symm_apply_apply] using h.1,h.2.1,
    h.2.2.trans (Nat.mul_le_mul_right _ hlen)⟩

private theorem probed_prefix [DecidableEq α] (x : α) (xs : List α) :
    x ∈ xs.take (SlotKernels.probe x xs).2 ↔ x ∈ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    by_cases he : x=y
    · simp [SlotKernels.probe,he]
    · simp [SlotKernels.probe,he,ih]

def probeRun [DecidableEq α] (enc : α → Word) (x : α) (xs : List α) : Execution :=
  let ids := (List.finRange xs.length).take (SlotKernels.probe x xs).2
  runBinary (ids.map address) (wire (List.ofFn (fun i : Fin xs.length ↦ enc (xs.get i))))

theorem probe_reads [DecidableEq α] (enc : α → Word) (inj : Function.Injective enc) (W : ℕ)
    (width : ∀ x, (enc x).length ≤ W) (x : α) (xs : List α) :
    let out := probeRun enc x xs
    let M := xs.length
    let n := (SlotKernels.probe x xs).2
    (enc x ∈ out.answers ↔ (SlotKernels.probe x xs).1=true) ∧
      out.ticks ≤ n*((M*(3*M+3)+1)+(4*(M*(W+1))+2*W+1)) := by
  let n := (SlotKernels.probe x xs).2
  let ids := (List.finRange xs.length).take n
  have p := SlotKernels.probe_spec x xs
  have result := reads ids (fun i : Fin xs.length ↦ enc (xs.get i)) W (fun i ↦ width _)
  have all : (List.finRange xs.length).map (fun i ↦ enc (xs.get i))=xs.map enc := by
    simpa only [List.map_map,Function.comp_def] using congrArg (fun ys ↦ ys.map enc) (List.map_get_finRange xs)
  have words : ids.map (fun i ↦ enc (xs.get i))=(xs.take n).map enc := by
    simpa only [ids,List.map_take] using congrArg (List.take n) all
  have count : ids.length=n := by simp only [ids,List.length_take,List.length_finRange,Nat.min_eq_left (show n ≤ xs.length from p.2)]
  constructor
  · change enc x ∈ (runBinary _ _).answers ↔ _
    rw [result.1,words,p.1]
    simp only [List.mem_map,decide_eq_true_eq]
    constructor
    · rintro ⟨a,ha,eq⟩; have eqx : a=x := inj eq; subst a; exact (probed_prefix x xs).mp ha
    · intro h; exact ⟨x,(probed_prefix x xs).mpr h,rfl⟩
  · exact result.2.2.trans_eq (by rw [count])

def slotWord (x : RationalRun.Slot m Δ) := encode (m*Δ) (finProdFinEquiv x).val

theorem slot_injective : Function.Injective (@slotWord m Δ) := by
  intro x y h
  apply finProdFinEquiv.injective; apply Fin.ext
  have hx := encode_val (m*Δ) (finProdFinEquiv x).val
    ((finProdFinEquiv x).isLt.trans_le (Nat.le_of_lt Nat.lt_two_pow_self))
  have hy := encode_val (m*Δ) (finProdFinEquiv y).val
    ((finProdFinEquiv y).isLt.trans_le (Nat.le_of_lt Nat.lt_two_pow_self))
  exact hx.symm.trans ((congrArg val h).trans hy)

theorem tracked_probe (t : RationalRun.State m J Δ) (j : Fin J) (i : Fin t.active.card) :
    letI := RationalRun.slotOrder m Δ
    let x := (RunCache.sortedIndex t i).val
    let xs := PhaseSupplier.ordered (t.tracked j)
    let out := probeRun slotWord x xs
    let M := xs.length
    (slotWord x ∈ out.answers ↔ x ∈ t.tracked j) ∧
      out.ticks ≤ (SlotKernels.probe x xs).2*((M*(3*M+3)+1)+(4*(M*(m*Δ+1))+2*(m*Δ)+1)) := by
  letI := RationalRun.slotOrder m Δ
  let x := (RunCache.sortedIndex t i).val
  let xs := PhaseSupplier.ordered (t.tracked j)
  have h := probe_reads (@slotWord m Δ) slot_injective (m*Δ) (fun x ↦ (encoded_length _ _).le) x xs
  have p := (SlotKernels.probe_spec x xs).1
  exact ⟨h.1.trans (by simp [p,xs,x]),h.2⟩

end UFL.CachedReadTrace
