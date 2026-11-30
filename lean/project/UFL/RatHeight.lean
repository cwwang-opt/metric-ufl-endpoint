import UFL.ScoreBits
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Field.Rat

namespace UFL.RatHeight

open UFL.ScoreBits Finset

theorem zero_b (b : ℕ) : Fits 0 b := fits_mono fits_zero (Nat.zero_le _)
theorem one_b (b : ℕ) : Fits 1 b := fits_mono fits_one (Nat.zero_le _)

theorem neg_fits {x : ℚ} {b : ℕ} (hx : Fits x b) : Fits (-x) b := by
  change (-x.num).natAbs ≤ _ ∧ x.den ≤ _
  simpa [Fits] using hx

theorem inv_fits {x : ℚ} {b : ℕ} (hx : Fits x b) : Fits x⁻¹ b := by
  unfold Fits
  rw [Rat.num_inv,Rat.den_inv,Int.natAbs_mul,Int.natAbs_sign,Int.natAbs_natCast]
  by_cases he : x.num=0
  · simp [he,Nat.one_le_pow]
  · simpa [he] using And.intro hx.2 hx.1

theorem div_fits {x y : ℚ} {b c : ℕ} (hx : Fits x b) (hy : Fits y c) : Fits (x/y) (b+c) := by
  rw [div_eq_mul_inv]; exact mul_fits hx (inv_fits hy)

theorem sum_fits (S : Finset I) (f : I → ℚ) (b : ℕ) (hf : ∀ i ∈ S, Fits (f i) b) :
    Fits (∑ i ∈ S, f i) (S.card*(b+1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using fits_zero
  | insert i S hi ih =>
    have h₁ := hf i (by simp)
    have h₂ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    apply fits_mono (add_fits h₁ h₂)
    simp only [Nat.add_mul,Nat.one_mul]; omega

theorem pow_fits {x : ℚ} {b : ℕ} (hx : Fits x b) (k : ℕ) : Fits (x^k) (k*b) := by
  induction k with
  | zero => simpa using fits_one
  | succ k ih => simpa [pow_succ,Nat.add_mul] using mul_fits ih hx

theorem nat_fits (k b : ℕ) (h : k ≤ 2^b) : Fits (k:ℚ) b := by simp [Fits,h,Nat.one_le_pow]

theorem factorial_fits (k : ℕ) : Fits (k.factorial:ℚ) (k*k) := by
  apply nat_fits
  have h : k ≤ 2^k := Nat.le_of_lt Nat.lt_two_pow_self
  exact Nat.le_trans (Nat.factorial_le_pow k) (by simpa [Nat.pow_mul] using Nat.pow_le_pow_left h k)

end UFL.RatHeight
