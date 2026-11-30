import UFL.ExecPipelineContract
import UFL.ExecRunFinish

namespace UFL.ExecPipeline
open UFL.RationalProblem UFL.LPMatrix
variable {m n : ℕ}

/-- Complete correctness of one explicit rational algorithm, relative to any supplied feasible
    LP vector, including empty sets. The algorithm evaluates neither the root nor a logarithm. -/
theorem solve_bound (p : Instance m n) (v : Var m n → ℚ) (hv : feasible v) :
    (objective p (solve p v hv):ℝ) ≤ (EndpointConstant.rho-(1/200)/((m+1:ℕ):ℝ))*(fractionalCost p v:ℝ) :=
  solve_bound_of_finish p v hv (fun hm hn w _ ↦ actual_finish p v hv hm (prepare p v hv hm hn) w)

#print axioms UFL.ExecPipeline.solve_bound

end UFL.ExecPipeline
