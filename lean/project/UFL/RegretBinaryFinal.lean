import UFL.RegretBinaryRun
import UFL.RegretBinaryMax

namespace UFL.RegretBinaryFinal
open Finset UFL.Regret UFL.ScoreBits UFL.ScalarProgram UFL.RegretBinaryExpr UFL.BoundaryMeter
variable {m n : ℕ}

private theorem maxCount (s : Counts m n) (i : Fin m) :
    (maxPass (List.ofFn (fun j => s.assigned j i)) (s.opened i)).1=repaired s i := by
  rw [(maxPass_spec _ _).1]; unfold repaired
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk; simp [List.mem_ofFn] at hk
    obtain ⟨j,rfl⟩ := hk
    exact Finset.le_sup (f:=fun j => s.assigned j i) (mem_univ j)
  · apply Finset.sup_le
    intro j _; exact Finset.le_sup (f:=id) (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩))

def fraction (t a : ℕ) (ha : a ≤ t) : Work ℚ :=
  let z := calcQ (intBits t) 3 (.node .div (.input a) (.input t))
    ⟨counter_height _ _ ha,counter_height _ _ (le_refl t)⟩ le_rfl
  ⟨z.value,z.cells⟩

theorem fraction_spec (t a : ℕ) (ha : a ≤ t) :
    (fraction t a ha).value=(a:ℚ)/t ∧ (fraction t a ha).ticks ≤ RegretBinaryExpr.budget (intBits t) 3 := by
  let q := calcQ (intBits t) 3 (.node .div (.input a) (.input t))
    ⟨counter_height _ _ ha,counter_height _ _ (le_refl t)⟩ le_rfl
  exact ⟨q.correct,q.limited⟩

def extractCost (m n t : ℕ) :=
  n*(m*RegretBinaryExpr.budget (intBits t) 3)+
    m*(n*RegretBinaryMax.unitCost (RegretBinaryNat.width t)+RegretBinaryExpr.budget (intBits t) 3)

def extractBits (D : Data m n) (μ T : ℕ) (s : Counts m n) (hs : s=run D μ T) :
    BinaryDecisions.Result (extract s T) (extractCost m n T) := by
  have hx (j i) : s.assigned j i ≤ T := by rw [hs]; exact ((count_inv D μ T).1 j i).2.1
  let X := matrixStore (fun j i => fraction T (s.assigned j i) (hx j i))
  let w := RegretBinaryNat.width T
  let C := Vector.ofFn (fun i => RegretBinaryMax.run w (List.ofFn (fun j => s.assigned j i)) (s.opened i))
  have room : T < 2^w := (Nat.lt_succ_self T).trans (RegretBinaryNat.room T)
  have ec (i) : (C.get i).value=repaired s i ∧ (C.get i).ticks=n*RegretBinaryMax.unitCost w := by
    have ho : s.opened i ≤ T := by rw [hs]; exact (count_inv D μ T).2.1 i
    have hx' (v) (hv : v ∈ List.ofFn (fun j => s.assigned j i)) : v < 2^w := by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
      exact (hx j i).trans_lt room
    obtain ⟨he,hc⟩ := RegretBinaryMax.run_spec w _ _ (ho.trans_lt room) hx'
    simpa [C,Vector.get_eq_getElem] using And.intro (he.trans (maxCount s i)) hc
  have hy (i) : (C.get i).value ≤ T := by rw [(ec i).1,hs]; exact (repaired_bounds D μ T i).1
  let Y := Vector.ofFn (fun i => fraction T (C.get i).value (hy i))
  let out := fractionView (matrixStore (fun j i => ((X.get j).get i).value)) (fun i => (Y.get i).value)
  have xspec (j i) : ((X.get j).get i).value=(s.assigned j i:ℚ)/T ∧
      ((X.get j).get i).ticks ≤ RegretBinaryExpr.budget (intBits T) 3 := by
    simpa only [X,matrixStore_get] using fraction_spec T _ (hx j i)
  have yspec (i) : (Y.get i).value=(repaired s i:ℚ)/T ∧ (Y.get i).ticks ≤ RegretBinaryExpr.budget (intBits T) 3 := by
    have ey : Y.get i=fraction T (C.get i).value (hy i) := by simp [Y,Vector.get_eq_getElem]
    obtain ⟨he,hc⟩ := fraction_spec T _ (hy i)
    rw [ey]
    exact ⟨he.trans (congrArg (fun a : ℕ => (a:ℚ)/T) (ec i).1),hc⟩
  refine ⟨out,(∑ j,∑ i,((X.get j).get i).ticks)+∑ i,((C.get i).ticks+(Y.get i).ticks),?_,?_⟩
  · apply fraction_ext
    · intro j i; simpa [out,fractionView,extract] using (xspec j i).1
    · intro i; simpa [out,fractionView,extract] using (yspec i).1
  · exact Nat.add_le_add (RegretBinaryRun.sumCap (fun j => RegretBinaryRun.sumCap (fun i => (xspec j i).2)))
      (RegretBinaryRun.sumCap (fun i => Nat.add_le_add (ec i).2.le (yspec i).2))

def costExpr (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (z : Fraction m n) : Expr :=
  .node .add (sumFin (fun i => .node .mul (.input (f i)) (.input (z.y i))))
    (sumFin (fun j => sumFin (fun i => .node .mul (.input (d j i)) (.input (z.x j i)))))

def terms (m n : ℕ) := (1+m*4)+(1+n*(1+m*4+1))+1

theorem cost_spec (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (z : Fraction m n) :
    value (costExpr f d z)=fractionalCost f d z ∧ size (costExpr f d z) ≤ terms m n := by
  refine ⟨by simp [costExpr,value,gate,sum_value,fractionalCost],?_⟩
  have hs := sum_size (fun i => Expr.node .mul (.input (f i)) (.input (z.y i))) 3 (fun _ => le_rfl)
  have hr (j) := sum_size (fun i => Expr.node .mul (.input (d j i)) (.input (z.x j i))) 3 (fun _ => le_rfl)
  have hc := sum_size (fun j => sumFin (fun i => Expr.node .mul (.input (d j i)) (.input (z.x j i))))
    (1+m*4) hr
  exact Nat.add_le_add_right (Nat.add_le_add hs hc) 1

theorem costLeaves (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (z : Fraction m n) (w : ℕ)
    (hf : ∀ i,Fits (f i) w) (hd : ∀ j i,Fits (d j i) w)
    (hy : ∀ i,Fits (z.y i) w) (hx : ∀ j i,Fits (z.x j i) w) : Leaves w (costExpr f d z) :=
  ⟨sum_leaves _ (fun i => ⟨hf i,hy i⟩),sum_leaves _ (fun j => sum_leaves _ (fun i => ⟨hd j i,hx j i⟩))⟩

end UFL.RegretBinaryFinal
