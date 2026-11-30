import UFL.BitReceipt
import UFL.BinaryFrontProgram
import UFL.FrontBitEnvelope
import UFL.OuterActual

/-! Execute the binary fractional solver, pass its computed fraction into the
    binary grid preparation, and pass that preparation into the complete scale
    scan. The cost is the sum of the three programs' declared work counters. -/
namespace UFL.BinaryEndpoint
open UFL.DensePipeline UFL.DenseEndpoint UFL.ExecPipeline UFL.BoundaryMeter
open UFL.BitEndpointCore
variable {m n : ℕ}

@[noinline] def positive (t : Table m n) (hm : 0 < m) (hn : 0 < n) : BitReceipt.Run t (Or.inr hm) := by
  let p := t.problem
  let front := BinaryFrontProgram.execute t hm hn
  let v := EndToEnd.vector front.fraction
  let out := OuterActual.runPrepared t v front.feasible hm hn front.input front.prepared
  exact ⟨out.value,front.cells,out.ticks,
    (OuterActual.correctPrepared t v front.feasible hm hn front.input front.prepared).trans
      (output_identity p hm hn front.fraction front.same front.feasible front.input front.prepared)⟩

theorem positive_limits (t : Table m n) (hm : 0 < m) (hn : 0 < n) (K k : ℕ)
    (unif : ∀ (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
      (P : Prepared t.problem v) (hp : P=prepare t.problem v hv hm hn),
      (OuterActual.runPrepared t v hv hm hn P hp).ticks ≤ K*(DenseSize.size t+1)^k) :
    let b := DenseSize.size t
    let r := positive t hm hn
    r.front ≤ RegretBinarySolve.allowance m n b+BinaryPreparing.allowance m n (Regret.outputBits m n) b ∧
    r.rounding ≤ K*(b+1)^k := by
  let front := BinaryFrontProgram.execute t hm hn
  exact ⟨front.limited,unif (EndToEnd.vector front.fraction) front.feasible front.input front.prepared⟩

@[noinline] def run (t : Table m n) (h : n=0 ∨ 0 < m) : BitReceipt.Run t h :=
  BitReceipt.guard (fun x hm hn ↦ positive x hm hn) t h

/-- One raw-input program with a polynomial bound for the explicit binary
    arithmetic and the table/finite-set access prices charged by its components. -/
theorem endpoint : ∃ A d : ℕ, ∀ {m n : ℕ} (t : Table m n) (h : n=0 ∨ 0 < m),
    let r := run t h
    DenseEndpoint.solve t=some r.value ∧ r.front+r.rounding ≤ A*(DenseSize.size t+1)^d ∧
    ∀ (O : Finset (Fin m)) (a : Fin n → Fin m), (∀ j,a j∈O) →
      (objective t.problem r.value.view:ℝ) ≤ 
        EndpointConstant.rho*(Regret.integralCost t.problem.fee t.problem.d O a:ℝ) := by
  obtain ⟨A,p,fa⟩ := FrontBitEnvelope.uniform
  obtain ⟨B,q,fb⟩ := OuterActual.commonPrepared
  refine ⟨A+B,max p q,fun t h ↦ BitReceipt.close (fun x hm hn ↦ positive x hm hn) _ _ ?_ t h⟩
  intro m n t hm hn
  let b := DenseSize.size t
  obtain ⟨hM,hN,_,_⟩ := DenseSize.covers t (Or.inr hm)
  obtain ⟨hc,hd⟩ := positive_limits t hm hn B q (fun v hv P eq ↦ fb t v hv hm hn P eq)
  exact merge_limit (hc.trans (fa m n b b hM hN le_rfl)) hd

#print axioms endpoint
end UFL.BinaryEndpoint
