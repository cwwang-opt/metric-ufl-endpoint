import UFL.BoundaryBitExtra
import UFL.ScalarProgram
import UFL.BinaryDecisions

namespace UFL.BinaryCopy
open UFL.ScoreBits UFL.ScalarProgram UFL.BoundaryMeter
set_option maxRecDepth 6000
attribute [local irreducible] Complexity.grid PrepParams.inverse BinaryWork.passCost ScalarProgram.perGate

def threshold (U m : ℕ) : Expr :=
  .node .div (.node .div (.input 1) (.input U)) (.input m)

def operand (U D : ℕ) (y : ℚ) : Expr :=
  .node .mul (.node .low (.input 1) (.node .div (.input y)
    (.node .sub (.input 1) (.node .div (.input 1) (.input U))))) (.input D)

def basis (m b : ℕ) :=
  b + ((PrepParams.inverse m).log2+1) + ((ExecPipeline.gridSize m).log2+1) + (m.log2+1)

def fieldWidth (m b : ℕ) := 11*(basis m b+1)

def charge (m b : ℕ) :=
  let H := fieldWidth m b
  16*perGate H+RationalWork.allowance (H+1)+(H+1)*BinaryWork.passCost (H+1)+2*(H+2)

private theorem basis_data (m b : ℕ) (y : ℚ) (hy : Fits y b) :
    let B := basis m b
    Fits y B ∧ Fits (PrepParams.inverse m:ℚ) B ∧ Fits (ExecPipeline.gridSize m:ℚ) B ∧ Fits (m:ℚ) B := by
  exact ⟨fits_mono hy (by unfold basis; omega),
    fits_mono (BoundaryBitExtra.natBits _) (by unfold basis; omega),
    fits_mono (BoundaryBitExtra.natBits _) (by unfold basis; omega),
    fits_mono (BoundaryBitExtra.natBits _) (by unfold basis; omega)⟩

private theorem leaves (m b : ℕ) (y : ℚ) (hy : Fits y b) :
    let B := basis m b
    let U := PrepParams.inverse m
    let D := ExecPipeline.gridSize m
    Leaves B (threshold U m) ∧ Leaves B (operand U D y) := by
  obtain ⟨hy',hU,hD,hm⟩ := basis_data m b y hy
  exact ⟨⟨⟨RatHeight.one_b _,hU⟩,hm⟩,
    ⟨⟨RatHeight.one_b _,hy',RatHeight.one_b _,RatHeight.one_b _,hU⟩,hD⟩⟩

def run (m b : ℕ) (y : ℚ) (hy : Fits y b) : Work ℕ :=
  let B := basis m b
  let H := fieldWidth m b
  let U := PrepParams.inverse m
  let D := ExecPipeline.gridSize m
  let t := threshold U m
  let g := operand U D y
  let h := leaves m b y hy
  have ht : size t*(B+1)≤H := by change 5*(B+1)≤11*(B+1); omega
  have hg : size g*(B+1)≤H := le_rfl
  let a := execute B H t h.1 ht
  let x := execute B H g h.2 hg
  have hat : Fits a.value H := a.correct.symm ▸ fits_mono (bounded t B h.1) ht
  have hyt : Fits y H := fits_mono hy (by dsimp [H,fieldWidth,B,basis]; omega)
  let test := BinaryDecisions.leTest H a.value y hat hyt
  let c := BoundaryBitExtra.ceilPass (H+1) x.value
  ⟨if test.value then c.1 else 0,a.cells+x.cells+test.cells+c.2⟩

theorem run_spec {m n b : ℕ} (p : RationalProblem.Instance m n) (hm : 0 < m)
    (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v) (i : Fin m) (hy : Fits (v (.inl i)) b) :
    (run m b (v (.inl i)) hy).value=((PreparingMeter.copies p v).get i).value ∧
      (run m b (v (.inl i)) hy).ticks ≤ charge m b := by
  let y := v (.inl i)
  let H := fieldWidth m b
  let B := basis m b
  let t := threshold (PrepParams.inverse m) m
  let g := operand (PrepParams.inverse m) (ExecPipeline.gridSize m) y
  let h := leaves m b y hy
  have ht : size t*(B+1)≤H := by change 5*(B+1)≤11*(B+1); omega
  have hg : size g*(B+1)≤H := le_rfl
  let a := execute B H t h.1 ht
  let x := execute B H g h.2 hg
  have ha : a.value=ExecPipeline.eps m/m := a.correct
  have hx : x.value=Grid.inflated (ExecPipeline.eps m) y*ExecPipeline.gridSize m := x.correct
  have hat : Fits a.value H := a.correct.symm ▸ fits_mono (bounded t B h.1) ht
  have hyt : Fits y H := fits_mono hy (by dsimp [H,fieldWidth,B,basis]; omega)
  let test := BinaryDecisions.leTest H a.value y hat hyt
  have htest := test.correct
  have hbudget := test.limited
  have hfit : Fits x.value H := x.correct.symm ▸ fits_mono (bounded g B h.2) hg
  have hz : 0≤x.value := by
    rw [hx]
    exact mul_nonneg (le_min (by norm_num) (div_nonneg (hv.1 _) (sub_nonneg.mpr (PrepParams.parameters m hm).2.2.1.le))) (Nat.cast_nonneg _)
  have hstrict := RationalTreeCost.strict_fits hfit
  have hc := BoundaryBitExtra.ceilPass_spec (H+1) x.value hz hstrict.1 hstrict.2
  change (if test.value then (BoundaryBitExtra.ceilPass (H+1) x.value).1 else 0)=_ ∧
    a.cells+x.cells+test.cells+(BoundaryBitExtra.ceilPass (H+1) x.value).2≤_
  have ht' : a.cells ≤ 5*perGate H := execute_cost B H t h.1 ht
  have hg' : x.cells ≤ 11*perGate H := execute_cost B H g h.2 hg
  rw [hc]
  constructor
  · rw [htest,ha,hx]
    simp only [PreparingMeter.copies,Vector.get_eq_getElem,Vector.getElem_ofFn,
      BoundaryPrepare.copyCount,BoundaryMeter.call,decide_eq_true_eq,y]
    by_cases h : ExecPipeline.eps m/m≤v (.inl i) <;> simp only [h,↓reduceIte]
  · change a.cells+x.cells+test.cells+((H+1)*BinaryWork.passCost (H+1)+2*(H+1+1)) ≤
      16*perGate H+RationalWork.allowance (H+1)+(H+1)*BinaryWork.passCost (H+1)+2*(H+2)
    omega

end UFL.BinaryCopy
