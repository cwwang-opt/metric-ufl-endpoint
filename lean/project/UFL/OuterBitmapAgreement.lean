import UFL.OuterBitmapPipeline
import UFL.OuterActualProgram

namespace UFL.OuterBitmapAgreement
open UFL.DensePipeline UFL.DenseEndpoint UFL.ExecPipeline UFL.OuterSetSlots
open UFL.OuterBitmapPipeline

/-- Equality of values with the binary-metered program for every correctly
    encoded input and every represented scale. The computational cost of the
    concrete bitmap program is a separate property. -/
theorem agrees (t : Table m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) (P : Prepared t.problem v) (hp : P=prepare t.problem v hv hm hn)
    (ownership : Vector Matrix n) (active : ℕ → Matrix)
    (hb : ∀ j,ownership.get j=slotRows (P.S j))
    (ha : ∀ k∈OuterScan.indices m,active k=slotRows
      (runState t.problem P (fun i ↦ ScaleGrid.factor (m+1) k*t.problem.fee i)).active) :
    OuterBitmapPipeline.run t.problem hm P.R ownership active=
      (OuterActual.runPrepared t v hv hm hn P hp).value :=
  (OuterBitmapPipeline.correct t.problem P hm ownership active hb ha).trans
    (OuterActual.correctPrepared t v hv hm hn P hp).symm

#print axioms agrees
end UFL.OuterBitmapAgreement
