import UFL.RawAlgorithm
import UFL.DenseInput

namespace UFL.DenseEndpoint
open UFL.DensePipeline UFL.ExecPipeline

structure Output (m n : ℕ) where
  sites : Finset (Fin m)
  assignments : Vector (Fin m) n
  served : ∀ j,assignments.get j ∈ sites

def pack (s : Solution m n) : Output m n :=
  ⟨s.sites,Vector.ofFn s.assign,fun j => by simpa [Vector.get_eq_getElem] using s.served j⟩

def Output.view (s : Output m n) : Solution m n := ⟨s.sites,s.assignments.get,s.served⟩

theorem pack_view (s : Solution m n) : (pack s).view=s := by
  cases s with
  | mk sites assign hs =>
    simp only [Output.view,pack,Solution.mk.injEq,true_and]
    funext j
    simp [Vector.get_eq_getElem]

/-- Entry point on the two explicit input arrays, with materialized assignment output.
For a valid metric table the unique infeasible dimension case is handled by returning `none`. -/
def solve (t : Table m n) : Option (Output m n) :=
  if h : n=0 ∨ 0 < m then some (pack (EndToEnd.algorithm t.problem h)) else none

theorem from_cost (t : Table m n) (h : n=0 ∨ 0 < m)
    (hc : ∀ (O : Finset (Fin m)) (a : Fin n → Fin m), (∀ j,a j∈O) →
      (objective t.problem (EndToEnd.algorithm t.problem h):ℝ) ≤
        EndpointConstant.rho*(Regret.integralCost t.problem.fee t.problem.d O a:ℝ)) :
    ∃ out, solve t=some out ∧ ∀ (O : Finset (Fin m)) (a : Fin n → Fin m), (∀ j, a j ∈ O) →
      (objective t.problem out.view:ℝ) ≤ EndpointConstant.rho*(Regret.integralCost t.problem.fee t.problem.d O a:ℝ) := by
  refine ⟨pack (EndToEnd.algorithm t.problem h),?_,?_⟩
  · simp only [solve,dif_pos h]
  intro O a ha
  rw [pack_view]
  exact hc O a ha

theorem infeasible (t : Table 0 n) (hn : 0 < n) : solve t=none := by simp [solve,Nat.ne_of_gt hn]

#print axioms from_cost
end UFL.DenseEndpoint
