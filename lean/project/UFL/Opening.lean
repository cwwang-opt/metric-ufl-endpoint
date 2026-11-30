import Mathlib

/-! Weighted opening cost under an exclusive pivot.
One fixed in-graph already suffices for the weighted first moment. -/

open Finset
open scoped BigOperators

namespace UFL.Opening

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Total fee of the active copies, each of mass `g`. -/
def current (g : ℝ) (fee : I → ℝ) : ℝ := ∑ i, g * fee i

/-- Pay the fee of one entire source facility and keep the unerased copies.
The physical own-group reset displaces exactly the copies marked erased in its own group. -/
def after (g : ℝ) (fee : I → ℝ) (incoming : I → Finset I) (h : I) : ℝ :=
  fee h + ∑ i, if h ∈ incoming i then 0 else g * fee i

/-- Sum of all individual deletion charges before multiplying by the source probability. -/
theorem sum_erased (g : ℝ) (fee : I → ℝ) (incoming : I → Finset I)
    (unit : ∀ i, (incoming i).card * g = 1) :
    (∑ h, ∑ i, if h ∈ incoming i then g * fee i else 0) = ∑ i, fee i := by
  classical
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hf : univ.filter (fun h => h ∈ incoming i) = incoming i := by ext h; simp
  simp only [← sum_filter, hf, sum_const, nsmul_eq_mul]
  rw [← mul_assoc, unit, one_mul]

/-- Exact weighted cancellation conditional on an entire admissible graph. -/
theorem sum_changes (g : ℝ) (fee : I → ℝ) (incoming : I → Finset I)
    (unit : ∀ i, (incoming i).card * g = 1) :
    (∑ h, (after g fee incoming h - current g fee)) = 0 := by
  classical
  have hdecomp (h : I) :
      (∑ i, if h ∈ incoming i then 0 else g * fee i) +
        (∑ i, if h ∈ incoming i then g * fee i else 0) = current g fee := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hh : h ∈ incoming i <;> simp [hh]
  calc
    _ = ∑ h, (fee h - ∑ i, if h ∈ incoming i then g * fee i else 0) := by
      apply sum_congr rfl
      intro h _
      unfold after
      linarith only [hdecomp h]
    _ = 0 := by rw [sum_sub_distrib, sum_erased g fee incoming unit, sub_self]

/-- Exclusive idle-plus-one-pivot expectation preserves every choice of facility fees. -/
theorem weighted_martingale (g s : ℝ) (fee : I → ℝ) (incoming : I → Finset I)
    (unit : ∀ i, (incoming i).card * g = 1) :
    (1 - s*g*Fintype.card I) * current g fee +
        (∑ h, s*g*after g fee incoming h) = current g fee := by
  have h := sum_changes g fee incoming unit
  rw [sum_sub_distrib] at h
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  rw [← mul_sum, sub_eq_zero.mp h]
  ring

end UFL.Opening
