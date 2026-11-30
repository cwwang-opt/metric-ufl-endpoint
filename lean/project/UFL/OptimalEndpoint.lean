import UFL.DenseEndpoint
import UFL.EndpointInterval

/-! The minimum over every feasible integral assignment is a specification.
    The executable solver never enumerates this set. -/
namespace UFL.OptimalEndpoint
open UFL.DensePipeline UFL.DenseEndpoint UFL.ExecPipeline UFL.RationalProblem
variable {m n : ℕ}

abbrev Competitor (m n : ℕ) := Finset (Fin m) × (Fin n → Fin m)

noncomputable def costs (p : Instance m n) : Finset ℚ :=
  ((Finset.univ : Finset (Competitor m n)).filter (fun x ↦ ∀ j,x.2 j∈x.1)).image
    (fun x ↦ Regret.integralCost p.fee p.d x.1 x.2)

theorem mem_costs (p : Instance m n) (q : ℚ) : q∈costs p ↔
    ∃ (O : Finset (Fin m)) (a : Fin n → Fin m), (∀ j,a j∈O) ∧ Regret.integralCost p.fee p.d O a=q := by
  simp only [costs,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Prod.exists]

theorem nonempty (t : Table m n) (h : n=0 ∨ 0 < m) : (costs t.problem).Nonempty := by
  let out := pack (EndToEnd.algorithm t.problem h)
  exact ⟨_,(mem_costs _ _).mpr ⟨out.sites,out.assignments.get,out.served,rfl⟩⟩

noncomputable def optimum (t : Table m n) (h : n=0 ∨ 0 < m) : ℚ :=
  (costs t.problem).min' (nonempty t h)

theorem optimum_le (t : Table m n) (h : n=0 ∨ 0 < m) (O : Finset (Fin m))
    (a : Fin n → Fin m) (ha : ∀ j,a j∈O) :
    optimum t h ≤ Regret.integralCost t.problem.fee t.problem.d O a :=
  Finset.min'_le _ _ ((mem_costs _ _).mpr ⟨O,a,ha,rfl⟩)

theorem attained (t : Table m n) (h : n=0 ∨ 0 < m) :
    ∃ (O : Finset (Fin m)) (a : Fin n → Fin m), (∀ j,a j∈O) ∧
      Regret.integralCost t.problem.fee t.problem.d O a=optimum t h :=
  (mem_costs _ _).mp (Finset.min'_mem _ _)

theorem endpoint (t : Table m n) (h : n=0 ∨ 0 < m) :
    ∃ out, DenseEndpoint.solve t=some out ∧
      (objective t.problem out.view:ℝ) ≤ EndpointConstant.rho*(optimum t h:ℝ) := by
  obtain ⟨O,a,ha,e⟩ := attained t h
  obtain ⟨out,he,hc⟩ := DenseEndpoint.endpoint t h
  exact ⟨out,he,e ▸ hc O a ha⟩

theorem decimal_below : (1463:ℝ)/1000 < EndpointConstant.rho := by
  linarith only [EndpointInterval.bracket.1]

#print axioms endpoint
end UFL.OptimalEndpoint
