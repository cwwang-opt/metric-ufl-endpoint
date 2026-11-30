import Mathlib

/-! Trimming is relative to opening mass, uniformly in the bit size of the fees. -/
open Finset
open scoped BigOperators

namespace UFL.Grid

variable {F : Type*} [Fintype F]

def retained (τ : ℚ) (x y : F → ℚ) (i : F) : ℚ :=
  if τ ≤ y i then x i else 0

theorem retained_nonneg (τ : ℚ) (x y : F → ℚ) (hx : ∀ i, 0 ≤ x i) (i : F) :
    0 ≤ retained τ x y i := by
  by_cases h : τ ≤ y i <;> simp [retained, h, hx]

/-- Each discarded site loses at most τ of any client's assignment. -/
theorem retained_mass (τ : ℚ) (x y : F → ℚ) (hτ : 0 ≤ τ)
    (hxy : ∀ i, x i ≤ y i) (hone : ∑ i, x i = 1) :
    1 - Fintype.card F * τ ≤ ∑ i, retained τ x y i := by
  have localBound (i : F) : x i - retained τ x y i ≤ τ := by
    by_cases hh : τ ≤ y i
    · simpa [retained, hh] using hτ
    · simpa [retained, hh] using (hxy i).trans (le_of_not_ge hh)
  have hsum := sum_le_sum (s := (univ : Finset F)) (fun i _ ↦ localBound i)
  simp only [sum_sub_distrib, hone, sum_const, card_univ, nsmul_eq_mul] at hsum
  linarith

def inflated (u : ℚ) (y : ℚ) : ℚ := min 1 (y / (1-u))

/-- Normalizing retained mass gives an independently feasible row for each client. -/
theorem normalized_row (u τ : ℚ) (x y d : F → ℚ) (hu : u < 1) (hτ : 0 ≤ τ)
    (hbudget : Fintype.card F * τ ≤ u) (hx : ∀ i, 0 ≤ x i)
    (hxy : ∀ i, x i ≤ y i) (hd : ∀ i, 0 ≤ d i) (hone : ∑ i, x i = 1) :
    let r := ∑ i, retained τ x y i
    (0 < r) ∧ (∑ i, retained τ x y i / r) = 1 ∧
    (∀ i, retained τ x y i / r ≤ if τ ≤ y i then inflated u (y i) else 0) ∧
    (∑ i, d i * (retained τ x y i / r)) ≤ (∑ i, d i * x i) / (1-u) := by
  dsimp only
  let r := ∑ i, retained τ x y i
  have hr : 1-u ≤ r := (sub_le_sub_left hbudget 1).trans (retained_mass τ x y hτ hxy hone)
  have hu' : 0 < 1-u := sub_pos.mpr hu
  have hr' := lt_of_lt_of_le hu' hr
  have hr0 := retained_nonneg τ x y hx
  have hx' (i : F) : retained τ x y i ≤ x i := by
    by_cases hi : τ ≤ y i <;> simp [retained, hi, hx]
  refine ⟨hr', ?_, ?_, ?_⟩
  · rw [← sum_div, div_self hr'.ne']
  · intro i
    by_cases hi : τ ≤ y i
    · rw [if_pos hi]
      apply le_min
      · apply (div_le_one hr').mpr
        exact single_le_sum (fun j _ ↦ hr0 j) (mem_univ i)
      · exact (div_le_div_of_nonneg_right ((hx' i).trans (hxy i)) hr'.le).trans
          (div_le_div_of_nonneg_left ((hx i).trans (hxy i)) hu' hr)
    · simp [retained, hi]
  · calc
      _ = (∑ i, d i * retained τ x y i) / r := by simp only [mul_div_assoc', sum_div, r]
      _ ≤ (∑ i, d i * x i) / r := div_le_div_of_nonneg_right
        (sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hx' i) (hd i))) hr'.le
      _ ≤ _ := div_le_div_of_nonneg_left (sum_nonneg (fun i _ ↦ mul_nonneg (hd i) (hx i))) hu' hr

def snapped (Δ : ℕ) (v : ℚ) : ℚ := (⌈v * Δ⌉₊ : ℚ) / Δ

theorem snapped_bounds (Δ : ℕ) (v : ℚ) (hΔ : 0 < Δ) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    v ≤ snapped Δ v ∧ snapped Δ v ≤ 1 ∧ snapped Δ v ≤ v + 1/(Δ : ℚ) := by
  have hd : (0 : ℚ) < Δ := by exact_mod_cast hΔ
  unfold snapped
  constructor
  · exact (le_div_iff₀ hd).mpr (Nat.le_ceil _)
  constructor
  · apply (div_le_one hd).mpr
    exact_mod_cast (Nat.ceil_le.mpr (show v * (Δ : ℚ) ≤ Δ by nlinarith))
  · apply (div_le_iff₀ hd).mpr
    have ha := Nat.ceil_lt_add_one (mul_nonneg hv hd.le)
    calc
      _ ≤ v * (Δ : ℚ) + 1 := ha.le
      _ = _ := by field_simp

theorem relative_snap (Δ : ℕ) (u τ v : ℚ) (hΔ : 0 < Δ) (hu : 0 ≤ u)
    (hτ : 0 ≤ τ) (hv : τ ≤ v) (hv1 : v ≤ 1) (hgrid : 1 / (Δ : ℚ) ≤ u * τ) :
    snapped Δ v ≤ (1+u)*v := by
  have h := (snapped_bounds Δ v hΔ (hτ.trans hv) hv1).2.2
  linarith only [h, hgrid, mul_le_mul_of_nonneg_left hv hu]

end UFL.Grid
