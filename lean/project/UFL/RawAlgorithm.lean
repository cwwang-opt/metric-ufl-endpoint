import UFL.ExecPipeline
import UFL.ComparatorMargin
import UFL.RegretWork

namespace UFL.EndToEnd
open Finset UFL.RationalProblem UFL.ExecPipeline UFL.LPMatrix
variable {m n : ℕ}

def vector (z : Regret.Fraction m n) : Var m n → ℚ
  | .inl i => z.y i
  | .inr (j,i) => z.x j i

theorem feasible_vector {z : Regret.Fraction m n} (h : Regret.Feasible z) : feasible (vector z) := by
  refine ⟨?_, fun i => (h.2.1 i).2, fun j i => (h.2.2 j i).2, h.1⟩
  rintro (i|⟨j,i⟩)
  · exact (h.2.1 i).1
  · exact (h.2.2 j i).1

theorem input_spec (p : Instance m n) (i : Fin m) :
    let z := Regret.arraySolve p.fee p.d p.fee0 p.d0 i
    Regret.Feasible z ∧ ∀ (S : Finset (Fin m)) (a : Fin n → Fin m), (∀ j, a j∈S) →
      Regret.fractionalCost p.fee p.d z ≤ (1+1/(1000*((m:ℚ)+1)))*Regret.integralCost p.fee p.d S a := by
  rw [Regret.arraySolve_eq]
  exact Regret.solve_spec p.fee p.d p.fee0 p.d0 i

def algorithm (p : Instance m n) (h : n=0 ∨ 0 < m) : Solution m n :=
  if hn : n=0 then emptySolution hn else
    let i : Fin m := ⟨0,h.resolve_left hn⟩
    let z := Regret.arraySolve p.fee p.d p.fee0 p.d0 i
    solve p (vector z) (feasible_vector (input_spec p i).1)

/-- Cost of the actual raw-input program under the rounding guarantee for its computed vector. -/
theorem endpoint_of_rounding (p : Instance m n) (h : n=0 ∨ 0 < m)
    (rounding : ∀ (z : Regret.Fraction m n) (hf : Regret.Feasible z),
      (objective p (solve p (vector z) (feasible_vector hf)):ℝ) ≤
        (EndpointConstant.rho-(1/200)/((m+1:ℕ):ℝ))*(Regret.fractionalCost p.fee p.d z:ℝ))
    (O : Finset (Fin m)) (a : Fin n → Fin m)
    (ha : ∀ j, a j ∈ O) : (objective p (algorithm p h):ℝ) ≤
      EndpointConstant.rho * (Regret.integralCost p.fee p.d O a:ℝ) := by
  have hO : 0 ≤ Regret.integralCost p.fee p.d O a :=
    add_nonneg (sum_nonneg (fun i _ => p.fee0 i)) (sum_nonneg (fun j _ => p.d0 j (a j)))
  by_cases hn : n=0
  · have hr : 0 ≤ EndpointConstant.rho := by
      linarith only [EndpointConstant.fixed_point,Real.exp_pos (-EndpointConstant.rho)]
    simp only [algorithm,dif_pos hn]
    subst n
    simpa [ExecPipeline.objective,emptySolution] using mul_nonneg hr (Rat.cast_nonneg.mpr hO)
  · let i : Fin m := ⟨0,h.resolve_left hn⟩
    let z := Regret.arraySolve p.fee p.d p.fee0 p.d0 i
    obtain ⟨hf,hb⟩ := input_spec p i
    apply ComparatorMargin.absorb m (Rat.cast_nonneg.mpr hO)
      (show (objective p (algorithm p h):ℝ) ≤ _*(Regret.fractionalCost p.fee p.d z:ℝ) from by
        simpa only [algorithm,dif_neg hn] using rounding z hf)
    have hh := Rat.cast_mono (K:=ℝ) (hb O a ha)
    simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
      Rat.cast_natCast,Nat.cast_add,Nat.cast_one] using hh

#print axioms endpoint_of_rounding
end UFL.EndToEnd
