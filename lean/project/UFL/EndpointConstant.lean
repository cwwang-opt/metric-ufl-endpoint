import Mathlib

namespace UFL.EndpointConstant

theorem exists_root : ∃ z : ℝ, z * Real.exp (1+z) = 2 := by
  let f := fun z : ℝ => z * Real.exp (1+z)
  have h0 : f 0 = 0 := by simp [f]
  have h1 : 2 ≤ f 1 := by
    dsimp [f]
    have h := Real.add_one_le_exp (1+1)
    linarith
  have hc : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) hc.continuousOn
    (show (2:ℝ) ∈ Set.Icc (f 0) (f 1) by exact ⟨by rw [h0]; norm_num,h1⟩)
  exact ⟨z,hz⟩

theorem unique_root {a b : ℝ} (ha : a*Real.exp (1+a)=2) (hb : b*Real.exp (1+b)=2) : a=b := by
  have pos (z:ℝ) (h : z*Real.exp (1+z)=2) : 0 < z := by
    by_contra! hn
    linarith only [mul_nonpos_of_nonpos_of_nonneg hn (Real.exp_pos (1+z)).le,h]
  have lt (y z:ℝ) (hy:0≤y) (hyz:y<z) : y*Real.exp (1+y) < z*Real.exp (1+z) := by
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hy).trans_lt
      (mul_lt_mul_of_pos_right hyz (Real.exp_pos _))
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (by have hh:=lt a b (pos a ha).le h; linarith only [ha,hb,hh])
  · exact h
  · exact False.elim (by have hh:=lt b a (pos b hb).le h; linarith only [ha,hb,hh])

noncomputable def z : ℝ := exists_root.choose
noncomputable def rho : ℝ := 1+z

theorem root_eq : z * Real.exp (1+z) = 2 := exists_root.choose_spec

theorem fixed_point : rho = 1+2*Real.exp (-rho) := by
  rw [rho,Real.exp_neg]
  have h : z = 2 / Real.exp (1+z) := (eq_div_iff (Real.exp_pos _).ne').mpr root_eq
  simpa only [div_eq_mul_inv] using congrArg (fun v:ℝ => 1+v) h

theorem fixed_point_unique {c:ℝ} (h : c=1+2*Real.exp (-c)) : c=rho := by
  rw [Real.exp_neg] at h
  have he : c-1 = 2/Real.exp c := by rw [div_eq_mul_inv]; linarith only [h]
  have hr : (c-1)*Real.exp (1+(c-1)) = 2 := by
    rw [show 1+(c-1)=c by ring]
    exact (eq_div_iff (Real.exp_pos _).ne').mp he
  have hu := unique_root hr root_eq
  unfold rho
  linarith

end UFL.EndpointConstant
