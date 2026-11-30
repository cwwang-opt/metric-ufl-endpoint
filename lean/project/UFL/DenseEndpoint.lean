import UFL.EndToEnd
import UFL.DenseAlgorithm

namespace UFL.DenseEndpoint
open UFL.DensePipeline UFL.ExecPipeline
variable {m n : ℕ}

/-- The deterministic solver emits a feasible set and a materialized assignment for every
customer. The bound is relative to every integral competitor on the original fee table. -/
theorem endpoint (t : Table m n) (h : n=0 ∨ 0 < m) :
    ∃ out, solve t=some out ∧ ∀ (O : Finset (Fin m)) (a : Fin n → Fin m), (∀ j,a j∈O) →
      (objective t.problem out.view:ℝ) ≤ EndpointConstant.rho*(Regret.integralCost t.problem.fee t.problem.d O a:ℝ) :=
  from_cost t h (EndToEnd.endpoint t.problem h)

#print axioms endpoint
end UFL.DenseEndpoint
