import UFL.OuterActualProgram
import UFL.OuterCost
import UFL.BinaryScheduleEnvelope

namespace UFL.OuterActual
open UFL.DensePipeline UFL.DenseEndpoint UFL.ExecPipeline

def coversCore (k d : ℕ) : Prop := ∀ {m n : ℕ} (t : Table m n) (hm : 0 < m),
  OuterShared.coreBits m n (RawRoundCost.width m (DenseSize.size t))+OuterShared.coreVisits m n ≤
    k*(DenseSize.size t+1)^d

theorem core_constants : ∃ k d : ℕ,coversCore k d :=
  ⟨BinaryScheduleEnvelope.top.weight,BinaryScheduleEnvelope.top.degree,fun t hm ↦
    BinaryScheduleEnvelope.for_table t (Or.inr hm)⟩

theorem commonPrepared : ∃ K d : ℕ, ∀ {m n : ℕ} (t : Table m n)
    (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v) (hm : 0 < m) (hn : 0 < n),
    ∀ (P : Prepared t.problem v) (hp : P=prepare t.problem v hv hm hn),
      (runPrepared t v hv hm hn P hp).ticks ≤ K*(DenseSize.size t+1)^d := by
  obtain ⟨k,e,h⟩ := core_constants
  obtain ⟨K,d,limit⟩ := OuterCost.polynomial k e
  refine ⟨K,d,?_⟩
  intro m n t v hv hm hn P hp
  have dims := DenseSize.covers t (Or.inr hm)
  have final := limit m n (DenseSize.size t) _ _ dims.1 dims.2.1 (h t hm)
  exact (prepared_spec t v hv hm hn P hp).2.trans final

theorem common : ∃ K d : ℕ, ∀ {m n : ℕ} (t : Table m n)
    (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v) (hm : 0 < m) (hn : 0 < n),
    (run t v hv hm hn).ticks ≤ K*(DenseSize.size t+1)^d := by
  obtain ⟨K,d,h⟩ := commonPrepared
  exact ⟨K,d,fun t v hv hm hn ↦ h t v hv hm hn (prepare t.problem v hv hm hn) rfl⟩

#print axioms correctPrepared
#print axioms commonPrepared
end UFL.OuterActual
