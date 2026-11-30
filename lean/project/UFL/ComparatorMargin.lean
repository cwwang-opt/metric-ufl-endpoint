import UFL.EndpointConstant
import UFL.Scalar

namespace UFL.ComparatorMargin
open UFL.EndpointConstant

/-- The certified, finite-size slack absorbs the relative error of a rational input solver. -/
theorem absorb (m : ℕ) {C L A : ℝ} (ha : 0 ≤ A)
    (hc : C ≤ (rho-(1/200)/((m+1:ℕ):ℝ))*L)
    (hl : L ≤ (1+1/(1000*((m+1:ℕ):ℝ)))*A) : C ≤ rho*A := by
  let k : ℝ := (m+1:ℕ)
  have hk : 1 ≤ k := by dsimp [k]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  obtain ⟨hz,hz'⟩ := Scalar.root_bracket root_eq
  have hr : 1 ≤ rho ∧ rho ≤ 2 := by unfold rho; constructor <;> linarith only [hz,hz']
  have ht : (0:ℝ) ≤ rho-(1/200)/k := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hk0).2
    nlinarith only [hr.1,hk,mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hk)]
  have hm : (rho-(1/200)/k)*(1+1/(1000*k)) ≤ rho := by
    field_simp [hk0.ne']
    nlinarith only [mul_le_mul_of_nonneg_right hr.2 hk0.le,hk]
  calc
    C ≤ (rho-(1/200)/k)*L := hc
    _ ≤ (rho-(1/200)/k)*((1+1/(1000*k))*A) := mul_le_mul_of_nonneg_left hl ht
    _ ≤ rho*A := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hm ha

end UFL.ComparatorMargin
