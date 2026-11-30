import UFL.PipelinePacking
import UFL.WorkComposition

namespace UFL.PipelineMeter
open UFL.BoundaryMeter UFL.ExecPipeline UFL.RationalProblem
variable {m n : ℕ}

def active (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (w : Fin m → ℚ) :=
  observe (RawRoundCost.measured p P w) RunCache.Frozen.view RationalRun.State.active

theorem active_spec (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (w : Fin m → ℚ) :
    (active p P w).follows (runState p P w).active (3*RunBudget.scheduleWork m n (PrepParams.inverse m)) :=
  observe_spec (RawRoundCost.measured p P w) RunCache.Frozen.view RationalRun.State.active
    (runState p P w) _ (RawRoundCost.measured_eq p P w).1 (RawRoundCost.measured_eq p P w).2

end UFL.PipelineMeter
