import UFL.RationalTreeCost

/-! Binary costs for forming actual row leaves. Eligibility uses a strict
    product-distance comparison, and accepted copies carry a binary product. -/
namespace UFL.RationalSetupCost
open UFL.Controller UFL.RunHeights UFL.DeRand UFL.RationalTreeCost

def times (u : ℕ) (x y : ℚ) (hx : ScoreBits.Fits x u) (hy : ScoreBits.Fits y u) : Out (x*y) :=
  let z := RationalWork.mul (u+1) x y
  let hz := (RationalWork.multiply (u+1) x y (strict_fits hx) (strict_fits hy)).1
  ⟨z.pack hz,z.cells,RationalWork.Fields.pack_eq _ hz⟩

theorem times_cost (u : ℕ) (x y : ℚ) (hx : ScoreBits.Fits x u) (hy : ScoreBits.Fits y u) :
    (times u x y hx hy).cells ≤ RationalWork.allowance (u+1) :=
  (RationalWork.multiply _ _ _ (strict_fits hx) (strict_fits hy)).2

def threshold (p : Data N J) (u : ℕ) (hp : Bounded p u) (j : Fin J) (i h : Fin N) : Bool × ℕ :=
  let prod := times u (p.retain j) (p.d j i) (hp.retain j) (hp.d j i)
  let cmp := RationalPrimitives.compare (2*u+1) (p.d j h) prod.value
  (!cmp.1,prod.cells+cmp.2)

theorem threshold_spec (p : Data N J) (u : ℕ) (hp : Bounded p u) (j : Fin J) (i h : Fin N) :
    (threshold p u hp j i h).1=decide (p.retain j*p.d j i < p.d j h) ∧
      (threshold p u hp j i h).2 ≤ RationalWork.allowance (u+1)+RationalWork.allowance (2*u+1) := by
  let prod := times u (p.retain j) (p.d j i) (hp.retain j) (hp.d j i)
  have hc : ScoreBits.Fits prod.value (2*u) := by
    rw [prod.correct]; simpa [two_mul] using ScoreBits.mul_fits (hp.retain j) (hp.d j i)
  have hd : ScoreBits.Fits (p.d j h) (2*u) := ScoreBits.fits_mono (hp.d j h) (by omega)
  have hh := RationalPrimitives.comparison _ (p.d j h) prod.value (strict_fits hd) (strict_fits hc)
  constructor
  · change (! (RationalPrimitives.compare (2*u+1) (p.d j h) prod.value).1)=_
    rw [hh.1,prod.correct]
    by_cases hx : p.retain j*p.d j i < p.d j h
    · simp [hx,not_le_of_gt hx]
    · simp [hx,le_of_not_gt hx]
  · exact Nat.add_le_add (times_cost _ _ _ _ _) hh.2

def keep (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) (j : Fin J) (i : Fin N) :
    Bool × ℕ :=
  if i ∉ p.track j then (false,0)
  else match z with
    | none => (true,0)
    | some h => if h ∉ p.track j then (true,0) else threshold p u hp j i h

theorem keep_spec (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) (j : Fin J) (i : Fin N) :
    (keep p u hp z j i).1=p.keep z j i ∧ (keep p u hp z j i).2 ≤
      RationalWork.allowance (u+1)+RationalWork.allowance (2*u+1) := by
  by_cases h : i ∈ p.track j
  · cases z with
    | none => simp [keep,Data.keep,h]
    | some a =>
      by_cases ha : a ∈ p.track j
      · simpa [keep,Data.keep,h,ha] using threshold_spec p u hp j i a
      · simp [keep,Data.keep,h,ha]
  · simp [keep,Data.keep,h]

def visit (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) (j : Fin J) :
    List (Fin N) → List (SiteCoeff N) × ℕ
  | [] => ([],0)
  | i::is =>
    let guard := keep p u hp z j i
    let tail := visit p u hp z j is
    if guard.1 then
      let c := times u p.g (p.d j i) hp.g (hp.d j i)
      (⟨i,p.g,c.value⟩::tail.1,guard.2+c.cells+tail.2)
    else (tail.1,guard.2+tail.2)

def leafAllowance (u : ℕ) := 2*RationalWork.allowance (u+1)+RationalWork.allowance (2*u+1)

theorem visit_spec (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) (j : Fin J)
    (is : List (Fin N)) :
    (visit p u hp z j is).1=(is.filter (p.keep z j)).map (fun i ↦ ⟨i,p.g,p.g*p.d j i⟩) ∧
      (visit p u hp z j is).2 ≤ is.length*leafAllowance u := by
  induction is with
  | nil => simp [visit]
  | cons i is ih =>
    have hg := keep_spec p u hp z j i
    have hc := times_cost u p.g (p.d j i) hp.g (hp.d j i)
    have he := (times u p.g (p.d j i) hp.g (hp.d j i)).correct
    by_cases h : p.keep z j i=true
    · have ht : (keep p u hp z j i).1=true := hg.1.trans h
      constructor
      · simp [visit,ht,h,he,ih.1]
      · simp only [visit,ht,ite_true,List.length_cons,Nat.add_mul,Nat.one_mul]
        unfold leafAllowance at *
        omega
    · have ht : (keep p u hp z j i).1=false := by rw [hg.1]; simpa using h
      constructor
      · simp [visit,ht,h,ih.1]
      · simp only [visit,ht,Bool.false_eq_true,↓reduceIte,List.length_cons,Nat.add_mul,Nat.one_mul]
        unfold leafAllowance at *
        omega

theorem row_leaves (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) (j : Fin J) :
    (visit p u hp z j (List.finRange N)).1=p.sites z j ∧
      (visit p u hp z j (List.finRange N)).2 ≤ N*leafAllowance u := by
  simpa [Data.sites,Data.eligible] using visit_spec p u hp z j (List.finRange N)

theorem customer_batch (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) :
    (∑ j : Fin J, (visit p u hp z j (List.finRange N)).2) ≤ J*(N*leafAllowance u) := by
  calc
    _ ≤ ∑ _ : Fin J, N*leafAllowance u := Finset.sum_le_sum fun j _ ↦ (row_leaves p u hp z j).2
    _ = _ := by simp

def capValue (p : Data N J) (u : ℕ) (z : Option (Fin N)) (j : Fin J) : ℚ × ℕ :=
  match z with
  | none => (p.cap j,0)
  | some i =>
    let cmp := RationalPrimitives.compare (u+1) (p.cap j) (p.d j i)
    (if cmp.1 then p.cap j else p.d j i,cmp.2)

theorem cap_spec (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) (j : Fin J) :
    (capValue p u z j).1=p.newCap z j ∧ (capValue p u z j).2 ≤ RationalWork.allowance (u+1) := by
  cases z with
  | none => simp [capValue,Data.newCap]
  | some i =>
    have hc := RationalPrimitives.comparison _ _ _ (strict_fits (hp.cap j)) (strict_fits (hp.d j i))
    constructor
    · by_cases h : p.cap j ≤ p.d j i
      · simp [capValue,Data.newCap,hc.1,h]
      · simp [capValue,Data.newCap,hc.1,h,min_eq_right (le_of_lt (lt_of_not_ge h))]
    · exact hc.2

def rowData (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) (j : Fin J) : AlignedRow N × ℕ :=
  let cap := capValue p u z j
  let sites := visit p u hp z j (List.finRange N)
  (⟨p.intercept,p.slope,cap.1,p.tail j,sites.1⟩,cap.2+sites.2)

theorem row_data_spec (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) (j : Fin J) :
    (rowData p u hp z j).1=⟨p.intercept,p.slope,p.newCap z j,p.tail j,p.sites z j⟩ ∧
      (rowData p u hp z j).2 ≤ RationalWork.allowance (u+1)+N*leafAllowance u :=
  ⟨by simp [rowData,(cap_spec p u hp z j).1,(row_leaves p u hp z j).1],
   Nat.add_le_add (cap_spec p u hp z j).2 (row_leaves p u hp z j).2⟩

def feeData (p : Data N J) (u : ℕ) (hp : Bounded p u) (i : Fin N) : Weight N × ℕ :=
  let fee := times u p.g (p.fee i) hp.g (hp.fee i)
  ((i,fee.value),fee.cells)

def dataCells (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) :=
  (∑ i : Fin N, (feeData p u hp i).2)+∑ j : Fin J, (rowData p u hp z j).2

theorem prepared_source (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) :
    (List.finRange N).map (fun i ↦ (feeData p u hp i).1)=p.fees ∧
      (List.finRange J).map (fun j ↦ (rowData p u hp z j).1)=p.rows z ∧
      dataCells p u hp z ≤ N*RationalWork.allowance (u+1)+J*(RationalWork.allowance (u+1)+N*leafAllowance u) := by
  refine ⟨?_,?_,?_⟩
  · unfold Data.fees; apply List.map_congr_left; intro i _
    exact congrArg (fun a ↦ (i,a)) (times u p.g (p.fee i) hp.g (hp.fee i)).correct
  · unfold Data.rows; apply List.map_congr_left; intro j _; exact (row_data_spec p u hp z j).1
  · unfold dataCells
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _ : Fin N, RationalWork.allowance (u+1) :=
          Finset.sum_le_sum fun i _ ↦ times_cost u p.g (p.fee i) hp.g (hp.fee i)
        _ = _ := by simp
    · calc
        _ ≤ ∑ _ : Fin J, (RationalWork.allowance (u+1)+N*leafAllowance u) :=
          Finset.sum_le_sum fun j _ ↦ (row_data_spec p u hp z j).2
        _ = _ := by simp

def preparedTree (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N))
    (v : DeRand.Vector N) : ScoreOperands.Tree :=
  ScoreOperands.stageTree (p.baseFee z) ((List.finRange N).map (fun i ↦ (feeData p u hp i).1))
    ((List.finRange J).map (fun j ↦ (rowData p u hp z j).1)) v

theorem prepared_tree_eq (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) (v : DeRand.Vector N) :
    preparedTree p u hp z v = PhysicalOperands.objectiveTree p z v := by
  have h := prepared_source p u hp z
  simp [preparedTree,PhysicalOperands.objectiveTree,h.1,h.2.1]

def preparedScore (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N≤M)
    (z : Option (Fin N)) (v : DeRand.Vector N) (hv : ∀ i, ScoreBits.Fits (v i) (2*u+1)) :=
  let e := preparedTree p u hp z v
  let H := PhysicalOperands.objectiveWidth M J u
  have hh : ScoreOperands.All H e := by
    dsimp only [e]; rw [prepared_tree_eq]; exact PhysicalOperands.objective_peak p u M hp hN z v hv
  execute H e hh

/-- All fee/row values fed to the arithmetic tree here come from the binary
    preparation. Both the accepted row scores and rejected comparisons agree. -/
theorem prepared_evaluation (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N≤M)
    (z : Option (Fin N)) (v : DeRand.Vector N) (hv : ∀ i, ScoreBits.Fits (v i) (2*u+1)) :
    let H := PhysicalOperands.objectiveWidth M J u
    let e := preparedTree p u hp z v
    ∃ hh : ScoreOperands.All H e, (execute H e hh).value=(p.source z).value v ∧
      dataCells p u hp z+(execute H e hh).cells ≤
        (N*RationalWork.allowance (u+1)+J*(RationalWork.allowance (u+1)+N*leafAllowance u))+
        StepCounts.scoreCost N J N*RationalWork.allowance (H+1) := by
  let H := PhysicalOperands.objectiveWidth M J u
  let P := fun e : ScoreOperands.Tree ↦ ∃ hh : ScoreOperands.All H e,
    (execute H e hh).value=(p.source z).value v ∧
    dataCells p u hp z+(execute H e hh).cells ≤
      (N*RationalWork.allowance (u+1)+J*(RationalWork.allowance (u+1)+N*leafAllowance u))+
      StepCounts.scoreCost N J N*RationalWork.allowance (H+1)
  change P (preparedTree p u hp z v)
  rw [prepared_tree_eq]
  have h := RationalTreeCost.objective p u M hp hN z v hv
  exact ⟨PhysicalOperands.objective_peak p u M hp hN z v hv,h.1,Nat.add_le_add (prepared_source p u hp z).2.2 h.2⟩

theorem prepared_score_spec (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N≤M)
    (z : Option (Fin N)) (v : DeRand.Vector N) (hv : ∀ i, ScoreBits.Fits (v i) (2*u+1)) :
    let result := preparedScore p u M hp hN z v hv
    result.value=(p.source z).value v ∧ dataCells p u hp z+result.cells ≤
      (N*RationalWork.allowance (u+1)+J*(RationalWork.allowance (u+1)+N*leafAllowance u))+
        StepCounts.scoreCost N J N*RationalWork.allowance (PhysicalOperands.objectiveWidth M J u+1) := by
  obtain ⟨_,h⟩ := prepared_evaluation p u M hp hN z v hv
  exact h

inductive Scalar where
  | product (x y : ℚ)
  | complement (x : ℚ)
  | idle (copyCount s g : ℚ)
  | retain (intercept slope g copyCount : ℚ)
  | tail (radius discount : ℚ)

def Scalar.tree : Scalar → ScoreOperands.Tree
  | .product x y => .node .mul (.lit x) (.lit y)
  | .complement x => .node .sub (.lit 1) (.lit x)
  | .idle n s g => .node .sub (.lit 1) (.node .mul (.lit n) (.node .mul (.lit s) (.lit g)))
  | .retain k b g c => .node .add (.lit k) (.node .mul (.lit b) (.node .mul (.lit g) (.lit c)))
  | .tail r d => .node .mul (.node .mul (.lit 5) (.lit r)) (.lit d)

def Scalar.value : Scalar → ℚ
  | .product x y => x*y
  | .complement x => 1-x
  | .idle n s g => 1-n*(s*g)
  | .retain k b g c => k+b*(g*c)
  | .tail r d => 5*r*d

theorem scalar_ops (s : Scalar) : (ScoreOperands.eval s.tree).value=s.value ∧
    (ScoreOperands.eval s.tree).ops ≤ 3 := by
  cases s <;> refine ⟨rfl,?_⟩ <;>
    norm_num [Scalar.tree,ScoreOperands.eval,StepCounts.atom,StepCounts.add,StepCounts.sub,StepCounts.mul]

theorem scalar_height (s : Scalar) (b : ℕ) (hh : ScoreOperands.Leaves b s.tree) :
    ScoreOperands.All (7*(b+1)) s.tree := by
  apply ScoreOperands.all_mono _ _ (ScoreOperands.all_nodes s.tree b hh)
  exact Nat.mul_le_mul_right _ (by have := (scalar_ops s).2; omega)

theorem scalar_execution (s : Scalar) (b : ℕ) (hh : ScoreOperands.Leaves b s.tree) :
    let result := execute (7*(b+1)) s.tree (scalar_height s b hh)
    result.value=s.value ∧ result.cells ≤ 3*RationalWork.allowance (7*(b+1)+1) :=
  ⟨(execute _ _ _).correct.trans (scalar_ops s).1,
   (execute_cost _ _ _).trans (Nat.mul_le_mul_right _ (scalar_ops s).2)⟩

theorem cached_scalar_fields (t : RationalRun.State m J Δ) (D : Fin m → Fin m → ℚ)
    (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ) (g s : ℚ) (n r T : ℕ) (j : Fin J) :
    let p := RunCache.cachedData t D d w R g s n r T
    let c := Precision.clockRat n r s
    p.retain j=(Scalar.retain (ClockCoefficients.intercept n c) (ClockCoefficients.slope n c)
      g (t.tracked j).card).value ∧
      p.tail j=(Scalar.tail (R j) ((1-s)^(T-(r+1)))).value ∧
      p.probability none=(Scalar.idle t.active.card s g).value := by
  simp [RunCache.cachedData,Scalar.value,Data.probability]

end UFL.RationalSetupCost
