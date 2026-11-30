import UFL.BitEndpointCore

namespace UFL.BitReceipt
open UFL.DensePipeline UFL.DenseEndpoint UFL.ExecPipeline
variable {m n : ℕ}

structure Receipt {α : Type} (expected : α) where
  value : α
  front : ℕ
  rounding : ℕ
  same : value=expected

abbrev Run (t : Table m n) (h : n=0 ∨ 0 < m) :=
  Receipt (pack (EndToEnd.algorithm t.problem h))

abbrev Positive := ∀ {m n : ℕ} (t : Table m n) (hm : 0 < m) (_ : 0 < n), Run t (Or.inr hm)

def guard (execute : Positive) (t : Table m n) (h : n=0 ∨ 0 < m) : Run t h :=
  if hn : n=0 then ⟨pack (emptySolution hn),0,0,by simp only [EndToEnd.algorithm,dif_pos hn]⟩
  else execute t (h.resolve_left hn) (Nat.pos_of_ne_zero hn)

theorem close (execute : Positive) (A d : ℕ)
    (hc : ∀ {m n : ℕ} (t : Table m n) (hm : 0 < m) (hn : 0 < n),
      let r := execute t hm hn
      r.front+r.rounding ≤ A*(DenseSize.size t+1)^d)
    (t : Table m n) (h : n=0 ∨ 0 < m) :
    let r := guard execute t h
    DenseEndpoint.solve t=some r.value ∧ r.front+r.rounding ≤ A*(DenseSize.size t+1)^d ∧
    ∀ (O : Finset (Fin m)) (a : Fin n → Fin m), (∀ j,a j∈O) →
      (objective t.problem r.value.view:ℝ) ≤
        EndpointConstant.rho*(Regret.integralCost t.problem.fee t.problem.d O a:ℝ) := by
  let r := guard execute t h
  obtain ⟨hs,hv⟩ := BitEndpointCore.cost t h r.value r.same
  refine ⟨hs,?_,hv⟩
  by_cases hn : n=0
  · simp only [guard,dif_pos hn,Nat.zero_add,Nat.zero_le]
  · simpa only [guard,dif_neg hn] using hc t (h.resolve_left hn) (Nat.pos_of_ne_zero hn)

end UFL.BitReceipt
