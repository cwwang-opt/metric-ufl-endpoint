import UFL.ExecPipelineProof
import UFL.RawAlgorithm

namespace UFL.EndToEnd
open Finset UFL.RationalProblem UFL.ExecPipeline UFL.LPMatrix
variable {m n : ℕ}

/-- A single deterministic program, supplied only the input instance, attains the
exact positive fixed-point bound against every competing integral solution. -/
theorem endpoint (p : Instance m n) (h : n=0 ∨ 0 < m) (O : Finset (Fin m)) (a : Fin n → Fin m)
    (ha : ∀ j, a j ∈ O) : (objective p (algorithm p h):ℝ) ≤
      EndpointConstant.rho*(Regret.integralCost p.fee p.d O a:ℝ) := by
  refine endpoint_of_rounding p h ?_ O a ha
  intro z hf
  have he : fractionalCost p (vector z)=Regret.fractionalCost p.fee p.d z := by
    simp only [fractionalCost,vector,Regret.fractionalCost,mul_comm]
  simpa only [he] using solve_bound p (vector z) (feasible_vector hf)

#print axioms endpoint
end UFL.EndToEnd
