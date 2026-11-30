import UFL.MeasuredEndpoint
import UFL.InputEnvelope

namespace UFL.MeasuredPolynomial
open UFL.DensePipeline UFL.PolynomialEnvelope UFL.UniformBudget

def formula : Form :=
  let m := Form.facilities
  let n := Form.customers
  let U := polyPrepParamsInverse m
  let D := polyRunBudgetGridCap m U
  let pack := n*D+m*(D*(m*D))+n*m+n*(n*(2*n+2)+n*(m*m))+n*(m*(2*m+2))
  let d := n*(2*m+2)
  let greedy := (m+1)*(m*(m*(d+d))+d)
  let each := 3*polyRunBudgetScheduleWork m n U+pack+greedy
  let reads := m+n*(2*m+1)
  let scans := (2000*(m+1)+1)*(each+(reads+reads))
  let prep := m*2+m*D+n*(D*((m*D)*(2*(m*D)+2)))+n*(2*D+1)
  InputEnvelope.regret m n+prep+scans+n*(m*(2*m+2))

theorem interpreted (m n b : ℕ) : formula.eval m n b=MeasuredEndpoint.bound m n := rfl

/-- One polynomial in the length of the explicit input bounds the complete composed
counter. Its component operation semantics are defined in the imported metered programs. -/
theorem endpoint : ∃ C k : ℕ, ∀ {m n : ℕ} (t : Table m n) (h : n=0 ∨ 0 < m),
    let r := MeasuredEndpoint.program t h
    DenseEndpoint.solve t=some r.value ∧ r.ticks ≤ C*(DenseSize.size t+1)^k ∧
    ∀ (O : Finset (Fin m)) (a : Fin n → Fin m), (∀ j,a j∈O) →
      (ExecPipeline.objective t.problem r.value.view:ℝ) ≤
        EndpointConstant.rho*(Regret.integralCost t.problem.fee t.problem.d O a:ℝ) := by
  refine ⟨formula.weight,formula.degree,?_⟩
  intro m n t h
  obtain ⟨hs,hw,hc⟩ := MeasuredEndpoint.cost_and_operations t h
  obtain ⟨hm,hn,_,_⟩ := DenseSize.covers t h
  exact ⟨hs,hw.trans (bounded formula m n (DenseSize.size t) (DenseSize.size t) hm hn le_rfl),hc⟩

#print axioms endpoint
end UFL.MeasuredPolynomial
