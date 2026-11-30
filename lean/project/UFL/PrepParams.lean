import UFL.Complexity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace UFL.PrepParams
open UFL.Complexity

def inverse (m : ℕ) : ℕ := 10000*(m+1)

/-- The explicit schedule has enough slots for relative trimming at tolerance u/m. -/
theorem parameters (m : ℕ) (hm : 0 < m) :
    let U := inverse m
    let Δ := grid m U
    let u : ℚ := 1/U
    let τ := u/m
    (0 < Δ) ∧ 0 ≤ u ∧ u < 1 ∧ 0 ≤ τ ∧ (m:ℚ)*τ ≤ u ∧
      1/(Δ:ℚ) ≤ u*τ ∧ 0 < stepDen m U ∧ m ≤ stepDen m U := by
  let U := inverse m
  let Δ := grid m U
  have hU : 1 < U := by dsimp [U,inverse]; omega
  have hmr : (0:ℚ) < m := by exact_mod_cast hm
  have hur : (1:ℚ) < U := by exact_mod_cast hU
  have hD : 0 < Δ := by dsimp [Δ,grid,side]; positivity
  have hd : (0:ℚ) < Δ := by exact_mod_cast hD
  have hpr : (m:ℚ)*U*U ≤ Δ := by exact_mod_cast pruning_budget m U hm
  have hs : m ≤ stepDen m U := by
    have hu : 1 ≤ 100*U := by omega
    have hl : 1 ≤ horizon m U + 1 := by omega
    have hp := Nat.mul_le_mul_right (m+2) hu
    have hpp := Nat.mul_le_mul_left (100*U*(m+2)) hl
    dsimp [stepDen]
    omega
  refine ⟨hD, by positivity, (div_lt_one (by positivity : (0:ℚ)<U)).mpr hur,
    by positivity, ?_, ?_, lt_of_lt_of_le hm hs, hs⟩
  · change (m:ℚ)*((1/(U:ℚ))/m) ≤ 1/(U:ℚ)
    field_simp [hmr.ne', (lt_trans zero_lt_one hur).ne'] <;> norm_num
  · change 1/(Δ:ℚ) ≤ (1/(U:ℚ))*((1/(U:ℚ))/m)
    have hpU : (0:ℚ) < U := lt_trans zero_lt_one hur
    field_simp [hmr.ne',hpU.ne',hd.ne'] <;> nlinarith only [hpr]

/-- Inequalities absorbing trimming and the global finite-time rounding error. -/
theorem absorb (u a : ℝ) (hu : 0 ≤ u) (hsmall : u ≤ 1/10) (ha : a ≤ 2) :
    (1+u)/(1-u) ≤ 1+10*u ∧ (a+u/8)/(1-u) ≤ a+10*u := by
  have hp : 0 < 1-u := by linarith
  have hh := mul_nonneg hu (sub_nonneg.mpr hsmall)
  constructor
  · apply (div_le_iff₀ hp).2
    nlinarith only [hh,hu]
  · apply (div_le_iff₀ hp).2
    nlinarith only [hh,hu,mul_le_mul_of_nonneg_right ha hu]

end UFL.PrepParams
