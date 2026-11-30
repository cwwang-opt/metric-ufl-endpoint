import UFL.DenseEndpoint
import UFL.MeasuredProgram

namespace UFL.MeasuredEndpoint
open UFL.DensePipeline UFL.ExecPipeline
variable {m n : ℕ}

theorem cost_and_operations (t : Table m n) (h : n=0 ∨ 0 < m) :
    let r := program t h
    DenseEndpoint.solve t=some r.value ∧ r.ticks ≤ bound m n ∧
      ∀ (O : Finset (Fin m)) (a : Fin n → Fin m), (∀ j,a j∈O) →
        (objective t.problem r.value.view:ℝ) ≤
          EndpointConstant.rho*(Regret.integralCost t.problem.fee t.problem.d O a:ℝ) := by
  obtain ⟨he,hw⟩ := program_spec t h
  obtain ⟨o,hout,hcost⟩ := DenseEndpoint.endpoint t h
  have hh : DenseEndpoint.solve t=some (program t h).value := by
    simp only [DenseEndpoint.solve,dif_pos h,he]
  have eq : (program t h).value=o := Option.some.inj (hh.symm.trans hout)
  refine ⟨hh,hw,?_⟩
  intro O a ha
  rw [eq]
  exact hcost O a ha

end UFL.MeasuredEndpoint
