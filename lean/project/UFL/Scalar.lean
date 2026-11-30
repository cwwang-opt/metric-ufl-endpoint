import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Certified endpoint scalar slack

The opening bound uses a quadratic coefficient of one quarter: squaring the global exponential
tangent at the half step already gives enough slack for the diagonal endpoint. -/

namespace UFL.Scalar

/-- The log of four suffices to locate the transcendental fixed point with rational arithmetic
    and the elementary tangent inequality. -/
theorem root_bracket {z : ℝ} (hroot : z * Real.exp (1 + z) = 2) :
    46/100 < z ∧ z < 47/100 := by
  have hloglo : 1385/1000 < Real.log 4 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_gt_d9]
  have hloghi : Real.log 4 < 139/100 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_lt_d9]
  have hpos : 0 < z := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos (1+z)).le
    linarith
  have hlo : (46/100) * Real.exp (1+46/100) < 2 := by
    have ht := Real.add_one_le_exp (Real.log 4 - (1+46/100))
    have ht' := mul_le_mul_of_nonneg_right ht (Real.exp_pos (1+46/100)).le
    rw [← Real.exp_add, sub_add_cancel, Real.exp_log (by norm_num : (0:ℝ)<4)] at ht'
    have hp := mul_lt_mul_of_pos_right hloglo (Real.exp_pos (1+46/100))
    nlinarith
  have hhi : 2 < (47/100) * Real.exp (1+47/100) := by
    have ht := Real.add_one_le_exp ((1+47/100) - Real.log 4)
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ)<4)] at ht
    linarith
  constructor
  · by_contra! h
    have ha := Real.exp_le_exp.mpr (show 1+z ≤ 1+46/100 by linarith)
    have hp := mul_le_mul h ha (Real.exp_pos _).le (by norm_num : (0:ℝ)≤46/100)
    linarith
  · by_contra! h
    have ha := Real.exp_le_exp.mpr (show 1+47/100 ≤ 1+z by linarith)
    have hp := mul_le_mul h ha (Real.exp_pos _).le hpos.le
    linarith

/-- The same fixed point also identifies the numerator of the scaled connection coefficient. -/
theorem connection_identity {z : ℝ} (hroot : z * Real.exp (1 + z) = 2) :
    (1+2/Real.exp 1)-1 = z * Real.exp z := by
  rw [Real.exp_add] at hroot
  have hpos := Real.exp_pos 1
  have h := (div_eq_iff hpos.ne').2 (show (2:ℝ) = (z * Real.exp z) * Real.exp 1 by linarith)
  linarith

/-- A strictly interior rational scale exists for every positive interval width. -/
theorem rational_scale (K z : ℝ) (hK : 0 < K) :
    ∃ d : ℚ, 0 < (d : ℝ) ∧ z + (3/100)/K < Real.log d ∧
      Real.log d < z + (4/100)/K := by
  have hab : z + (3/100)/K < z + (4/100)/K := by
    have h := div_lt_div_of_pos_right (show (3/100:ℝ)<4/100 by norm_num) hK
    linarith
  obtain ⟨r, hr, hs⟩ := exists_rat_btwn (Real.exp_lt_exp.mpr hab)
  have hp := (Real.exp_pos _).trans hr
  refine ⟨r, hp, ?_, ?_⟩
  · exact (Real.lt_log_iff_exp_lt hp).2 hr
  · exact (Real.log_lt_iff_lt_exp hp).2 hs

/-- Squared exponential tangent, convenient for the opening coefficient at finite K. -/
theorem exp_neg_lower (t : ℝ) (ht : t ≤ 1) :
    1 - t + t^2/4 ≤ Real.exp (-t) := by
  have h := Real.add_one_le_exp (-t/2)
  have hleft : 0 ≤ 1-t/2 := by linarith
  have hx : Real.exp (-t/2) * Real.exp (-t/2) = Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod := mul_nonneg
    (show 0 ≤ Real.exp (-t/2) - (1-t/2) by linarith)
    (add_nonneg (Real.exp_pos (-t/2)).le hleft)
  nlinarith

/-- Upper exponential bound for the change in the connection coefficient. -/
theorem exp_neg_upper (t : ℝ) (hzero : 0 ≤ t) (hone : t ≤ 1) :
    Real.exp (-t) ≤ 1-t/2 := by
  apply (le_of_mul_le_mul_right ?_ (Real.exp_pos t))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hhalf : 0 ≤ 1-t/2 := by linarith
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) hhalf
  nlinarith [mul_nonneg hzero (sub_nonneg.mpr hone)]

/-- Explicit finite-size endpoint slack for both coefficients. Here z is the positive fixed
    point minus one, with its defining relation encoded in the connection numerator z*exp z. -/
theorem endpoints (K z l : ℝ) (hK : 1 ≤ K)
    (hzlo : 46/100 ≤ z) (hzhi : z ≤ 47/100)
    (hlo : z + (3/100)/K ≤ l) (hhi : l ≤ z + (4/100)/K) :
    1 + (1/1000)/K + K*(1 - Real.exp (-(l/K))) ≤ 1+z-(1/200)/K ∧
    1 + (z*Real.exp z + (1/1000)/K)/Real.exp l ≤ 1+z-(1/200)/K := by
  have hKpos : 0 < K := by linarith
  have hK0 := ne_of_gt hKpos
  have hz : 0 ≤ z := by linarith
  have hs : 0 ≤ (3/100 : ℝ)/K := by positivity
  have hsf : (3/100 : ℝ)/K ≤ 1 := (div_le_iff₀ hKpos).2 (by linarith)
  have hsf' : (4/100 : ℝ)/K ≤ 4/100 :=
    (div_le_iff₀ hKpos).2 (by linarith)
  have hl : 0 ≤ l := by linarith
  have hlt : l/K ≤ 1 := (div_le_iff₀ hKpos).2 (by linarith)
  constructor
  · have hquad := exp_neg_lower (l/K) hlt
    have hagan : K*(1 - Real.exp (-(l/K))) ≤ K*(l/K - (l/K)^2/4) :=
      mul_le_mul_of_nonneg_left (by linarith only [hquad]) hKpos.le
    have hid : K*(l/K - (l/K)^2/4) = l - (l^2/4)/K := by field_simp
    rw [hid] at hagan
    have hlow : 46/100 ≤ l := by linarith
    have hsquare := mul_nonneg (sub_nonneg.mpr hlow)
      (show 0 ≤ l + 46/100 by linarith)
    have hgain : (1/1000:ℝ) + 4/100 + 1/200 ≤ l^2/4 := by nlinarith
    have hgain' := div_le_div_of_nonneg_right hgain hKpos.le
    rw [add_div, add_div] at hgain'
    linarith
  · have hle : Real.exp (z-l) ≤ Real.exp (-((3/100)/K)) :=
      Real.exp_le_exp.mpr (by linarith)
    have he := exp_neg_upper ((3/100)/K) hs hsf
    have hzexp := mul_le_mul_of_nonneg_left (hle.trans he) hz
    have hexp1 : 1 ≤ Real.exp l := by simpa using Real.exp_le_exp.mpr hl
    have heta : (1/1000 : ℝ)/K / Real.exp l ≤ (1/1000)/K := by
      apply (div_le_iff₀ (Real.exp_pos l)).2
      have := mul_le_mul_of_nonneg_left hexp1 (show 0 ≤ (1/1000 : ℝ)/K by positivity)
      simpa using this
    have hcost : (z * Real.exp z + (1/1000)/K)/Real.exp l =
        z * Real.exp (z-l) + (1/1000)/K/Real.exp l := by
      rw [Real.exp_sub, add_div, mul_div_assoc]
    rw [hcost]
    have hmargin : (1/1000 : ℝ) + 1/200 ≤ z * (3/100) / 2 := by linarith
    have hmargin' := div_le_div_of_nonneg_right hmargin hKpos.le
    rw [add_div] at hmargin'
    have hprod : z * (1 - (3/100/K)/2) = z - (z*(3/100)/2)/K := by ring
    rw [hprod] at hzexp
    linarith

end UFL.Scalar
