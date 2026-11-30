import UFL.ExecSeedWeak
import UFL.ExecScalarScan

open Finset
open scoped BigOperators
namespace UFL.ExecPipeline
open UFL.RationalProblem UFL.LPMatrix UFL.LPInterface
variable {m n : ℕ}

theorem scan_bound (p : Instance m n) (v : Var m n → ℚ) (hv : feasible v) (hm : 0 < m) (hn : 0 < n)
    (P : Prepared p v) (bound : ∀ w : Fin m → ℚ,(∀ i,0 ≤ w i) → TerminalBound p v hv P w) :
    (stateCost p (scan p P hm):ℝ) ≤
      (EndpointConstant.rho-(1/200)/((m+1:ℕ):ℝ))*(fractionalCost p v:ℝ) :=
  scan_bound_of_weak p v hv hm hn P (fun w hw ↦ valid_of_finished p v hv hm hn P w hw (bound w hw))

theorem solve_bound_of_finish (p : Instance m n) (v : Var m n → ℚ) (hv : feasible v)
    (bound : ∀ (hm : 0 < m) (hn : 0 < n) (w : Fin m → ℚ), (∀ i,0 ≤ w i) →
      TerminalBound p v hv (prepare p v hv hm hn) w) :
    (objective p (solve p v hv):ℝ) ≤ (EndpointConstant.rho-(1/200)/((m+1:ℕ):ℝ))*(fractionalCost p v:ℝ) := by
  by_cases hn : n=0
  · subst n
    have hr : 1 ≤ EndpointConstant.rho := by
      linarith only [EndpointConstant.fixed_point,Real.exp_pos (-EndpointConstant.rho)]
    have hK : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
    have ht := div_le_self (by norm_num : (0:ℝ) ≤ 1/200) hK
    have hc : 0 ≤ EndpointConstant.rho-(1/200)/((m+1:ℕ):ℝ) := by linarith
    have hf : 0 ≤ (∑ i,p.fee i*v (.inl i):ℚ) := sum_nonneg (fun i _ ↦ mul_nonneg (p.fee0 i) (hv.1 _))
    simpa [solve,emptySolution,objective,fractionalCost] using mul_nonneg hc (Rat.cast_nonneg.mpr hf)
  · let hp := Nat.pos_of_ne_zero hn
    let hm := positive_facilities v hv hp
    simpa only [solve,dif_neg hn,cost_eq] using scan_bound p v hv hm hp (prepare p v hv hm hp) (bound hm hp)

end UFL.ExecPipeline
