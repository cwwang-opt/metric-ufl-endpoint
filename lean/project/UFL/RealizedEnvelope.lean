import UFL.RealizedRounding
import UFL.RawRoundCost

/-! Invoke the bit-evaluated core directly on the explicit input table, for any
    enumerated scale. The common polynomial dominating the two resource bounds
    is supplied by `BinaryScheduleEnvelope.for_table`. -/
namespace UFL.RealizedEnvelope
open UFL.DensePipeline

def atScale (t : Table m j) (v : LPMatrix.Var m j → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hj : 0 < j) (k : ℕ) (hk : k ∈ ScaleGrid.candidates (m+1)) :=
  let U := PrepParams.inverse m
  let T := Complexity.rounds m U
  let p := t.problem
  let P := ExecPipeline.prepare p v hv hm hj
  let b := RawRoundCost.width m (DenseSize.size t)
  let hs := RawRoundCost.inputs t v hv hm hj k hk
  RealizedRounding.executeRounds p.d (fun i ↦ ScaleGrid.factor (m+1) k*p.fee i) P.R
    (1/(Complexity.grid m U:ℚ)) (1/(Complexity.stepDen m U:ℚ)) U T b P.A P.S
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2

theorem dense (t : Table m j) (v : LPMatrix.Var m j → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hj : 0 < j) (k : ℕ) (hk : k ∈ ScaleGrid.candidates (m+1)) :
    let out := atScale t v hv hm hj k hk
    let p := t.problem
    let w := fun i ↦ ScaleGrid.factor (m+1) k*p.fee i
    let U := PrepParams.inverse m
    let T := Complexity.rounds m U
    let D := Complexity.grid m U
    let b := RawRoundCost.width m (DenseSize.size t)
    out.current.view=ExecPipeline.runState p (ExecPipeline.prepare p v hv hm hj) w ∧
      out.binary+out.visits ≤ RealizedRounding.binaryBudget m j D U T b+RealizedRounding.visitBudget m j D T :=
  ⟨(atScale t v hv hm hj k hk).same,Nat.add_le_add (atScale t v hv hm hj k hk).binary_le
    (atScale t v hv hm hj k hk).visits_le⟩

end UFL.RealizedEnvelope
