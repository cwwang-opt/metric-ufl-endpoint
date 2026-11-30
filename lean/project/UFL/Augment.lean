import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Finite greedy augmentation

The breakpoints are in increasing order. A fixed-prefix interval carries its actual facility
and connection costs. At a breakpoint the facilities removed have total connection loss equal
to their cost times the breakpoint ratio. Repeated breakpoints represent padding to the common
bound on the number of intervals. -/

open Finset
open scoped BigOperators

namespace UFL.Augment

/-- When a site is added, its positive-part gain is exactly the decrease in nearest-distance
    service cost. Zero distances and ties are included. -/
theorem opening_gain {n : ℕ} (old d : Fin n → ℝ) :
    (∑ j, old j) - (∑ j, min (old j) (d j)) = ∑ j, max (old j - d j) 0 := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : old j ≤ d j
  · simp only [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · have h' : d j ≤ old j := le_of_not_ge h
    simp only [min_eq_right h', max_eq_left (sub_nonneg.mpr h')]

/-- The best scaled gain cannot increase after any nearest-distance improvement. Applied to
    every remaining facility, this also covers ties in selecting the greedy move. -/
theorem residual_cap {n : ℕ} (before after d : Fin n → ℝ) (r f : ℝ)
    (hnear : ∀ j, after j ≤ before j) (hf : 0 < f)
    (hmax : (∑ j, max (before j - d j) 0) ≤ r*f) :
    (∑ j, max (after j - d j) 0)/f ≤ r := by
  apply (div_le_iff₀ hf).2
  exact (sum_le_sum (fun j _ ↦ max_le_max (sub_le_sub_right (hnear j) _) le_rfl)).trans hmax

/-- The product of the local scale ratios telescopes for any number of intervals. -/
theorem breakpoint_product (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) (n : ℕ) :
    (∏ i ∈ range n, t i / t (i + 1)) = t 0 / t n := by
  induction n with
  | zero => simp [(ht 0).ne']
  | succ n ih =>
    rw [prod_range_succ, ih]
    field_simp [(ht n).ne', (ht (n + 1)).ne']

/-- Cardinality-sensitive AM-GM. The bound is exact on equally spaced log-breakpoints. -/
theorem finite_charge (K : ℕ) (hK : 0 < K) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) :
    (∑ i ∈ range K, (1 - t i / t (i + 1))) ≤
      (K : ℝ) * (1 - (t 0 / t K) ^ ((K : ℝ)⁻¹)) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  let r : ℕ → ℝ := fun i ↦ t i / t (i + 1)
  have hmean := Real.geom_mean_le_arith_mean (range K) (fun _ : ℕ ↦ (1 : ℝ)) r
    (by simp) (by simpa using hKR) (fun i _ ↦ (div_pos (ht i) (ht (i+1))).le)
  have hmean' : (∏ i ∈ range K, r i) ^ ((K : ℝ)⁻¹) ≤ (∑ i ∈ range K, r i) / K := by
    simpa using hmean
  have hsum := (le_div_iff₀ hKR).mp hmean'
  change (∏ i ∈ range K, t i / t (i+1)) ^ _ * _ ≤ _ at hsum
  rw [breakpoint_product t ht K] at hsum
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  change (K : ℝ) - (∑ i ∈ range K, r i) ≤ _
  linarith

/-- A single interval's cost increase follows from the gap bound at its cheaper scale. -/
theorem interval_charge (u v c f : ℝ) (hu : 0 < u) (horder : u ≤ v) (hgap : c ≤ u*f) :
    c/u - c/v ≤ (1-u/v)*f := by
  have hv : 0 < v := lt_of_lt_of_le hu horder
  have hdiff : 0 ≤ 1/u - 1/v := by
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hu horder)
  have h := mul_le_mul_of_nonneg_right hgap hdiff
  calc
    c/u - c/v = c * (1/u - 1/v) := by ring
    _ ≤ (u*f) * (1/u - 1/v) := h
    _ = (1-u/v)*f := by field_simp

/-- A sum of consecutive differences telescopes for an arbitrary real sequence. -/
theorem sum_drop (g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (g i - g (i+1))) = g 0 - g n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- An arbitrary number of openings above the upper threshold are fully paid from savings. -/
theorem high_prefix (N : ℕ) (delta : ℝ) (F C : ℕ → ℝ)
    (hgain : ∀ i < N, delta * (F (i+1) - F i) ≤ C i - C (i+1)) :
    delta * (F N - F 0) ≤ C 0 - C N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi ↦ hgain i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have last := hgain n (Nat.lt_succ_self n)
    linarith

/-- Express the reciprocal geometric mean in the log-scale form used by the scalar argument. -/
theorem charge_log_form (delta K : ℝ) (hd : 0 < delta) :
    (1/delta) ^ (K⁻¹) = Real.exp (-(Real.log delta / K)) := by
  rw [Real.rpow_def_of_pos (one_div_pos.mpr hd), one_div, Real.log_inv]
  congr 1
  ring

/-- Equation (1) for a finite threshold trace, using only the threshold gain cap and the
    exact gain/cost balance of each block of tied greedy moves. Costs on the high-scale
    prefix are compared to the original seed using the total gains of those moves. -/
theorem finite_augmentation (K : ℕ) (hK : 0 < K) (t F C : ℕ → ℝ)
    (Fstar Cstar Fseed Cseed : ℝ) (hFstar : 0 ≤ Fstar)
    (ht : ∀ i, 0 < t i) (h0 : t 0 = 1)
    (horder : ∀ i < K, t i ≤ t (i+1))
    (hcap : ∀ i < K, C i - Cstar ≤ t i * Fstar)
    (hjump : ∀ i < K, F i + (C i - Cstar)/t (i+1) =
      F (i+1) + (C (i+1) - Cstar)/t (i+1))
    (hseed : t K * (F K - Fseed) ≤ Cseed - C K) :
    F 0 + C 0 ≤ Fseed + Cseed / t K + (1 - 1/t K)*Cstar +
      (K : ℝ)*(1 - (1/t K) ^ ((K : ℝ)⁻¹))*Fstar := by
  let g : ℕ → ℝ := fun i ↦ F i + (C i - Cstar)/t i
  have hone (i : ℕ) (hi : i < K) : g i - g (i+1) ≤ (1 - t i / t (i+1))*Fstar := by
    have h := interval_charge (t i) (t (i+1)) (C i-Cstar) Fstar
      (ht i) (horder i hi) (hcap i hi)
    dsimp [g]
    linarith [hjump i hi]
  have hsum := sum_le_sum (s := range K) (fun i hi ↦ hone i (mem_range.mp hi))
  rw [sum_drop g K, ← sum_mul] at hsum
  have hcharge := finite_charge K hK t ht
  rw [h0] at hcharge
  have hcombined := hsum.trans (mul_le_mul_of_nonneg_right hcharge hFstar)
  have hseed' : F K - Fseed ≤ (Cseed-C K)/t K :=
    (le_div_iff₀ (ht K)).2 (by linarith only [hseed])
  dsimp [g] at hcombined
  rw [h0, div_one] at hcombined
  simp only [div_eq_mul_inv] at hseed' hcombined ⊢
  linarith

/-- The threshold cap follows from the per-client LP rows for any feasible comparator.
    The first argument of each distance is the client; every index has finite support. -/
theorem comparator_cap {m n : ℕ} (d : Fin n → Fin m → ℝ) (old : Fin n → ℝ)
    (x : Fin n → Fin m → ℝ) (y fee : Fin m → ℝ) (t : ℝ)
    (hx : ∀ j i, 0 ≤ x j i) (hxy : ∀ j i, x j i ≤ y i)
    (hy : ∀ i, 0 ≤ y i) (hrow : ∀ j, ∑ i, x j i = 1)
    (hgreedy : ∀ i, (∑ j, max (old j - d j i) 0) ≤ t * fee i) :
    (∑ j, old j) - (∑ j, ∑ i, x j i * d j i) ≤ t * (∑ i, fee i * y i) := by
  have hclient (j : Fin n) :
      old j - (∑ i, x j i * d j i) ≤ ∑ i, y i * max (old j - d j i) 0 := by
    calc
      _ = ∑ i, x j i * (old j - d j i) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hrow, one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (hx j i)).trans
          (mul_le_mul_of_nonneg_right (hxy j i) (le_max_right _ _))
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j, ∑ i, y i * max (old j - d j i) 0 := sum_le_sum (fun j _ ↦ hclient j)
    _ = ∑ i, y i * (∑ j, max (old j - d j i) 0) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ i, y i * (t*fee i) :=
      sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hgreedy i) (hy i))
    _ = _ := by simp only [mul_sum]; apply sum_congr rfl; intros; ring

/-- Upper-clipped greedy gain ratios, indexed by the current solution. -/
def clipped (delta : ℝ) (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => delta
  | n+1 => min delta (r n)

/-- Direct version of (1) operating on individual greedy moves, including repeated ratios,
    above-scale openings, and final no-ops. For the last state the maximum residual ratio is
    at most one; its cost is copied forward with assigned ratio one and zero gain/fee. -/
theorem greedy_moves (K : ℕ) (hK : 0 < K) (delta : ℝ) (hd : 1 ≤ delta)
    (F C r : ℕ → ℝ) (Fstar Cstar : ℝ) (hf : 0 ≤ Fstar)
    (hmin : ∀ i, 1 ≤ r i) (hdesc : ∀ i, r (i+1) ≤ r i) (hlast : r (K-1) = 1)
    (hfees : ∀ i < K, 0 ≤ F (i+1) - F i)
    (hgain : ∀ i < K, C i - C (i+1) = r i * (F (i+1) - F i))
    (hcap : ∀ i < K, C i - Cstar ≤ r i * Fstar) :
    F K + C K ≤ F 0 + C 0/delta + (1 - 1/delta)*Cstar +
      (K : ℝ)*(1 - (1/delta) ^ ((K : ℝ)⁻¹))*Fstar := by
  let t := clipped delta r
  have ht (i : ℕ) : 0 < t i := by
    cases i with
    | zero => exact lt_of_lt_of_le zero_lt_one hd
    | succ i => exact lt_min (lt_of_lt_of_le zero_lt_one hd) (lt_of_lt_of_le zero_lt_one (hmin i))
  have hfirst : t 0 = delta := rfl
  have hend : t K = 1 := by
    cases K with
    | zero => omega
    | succ k =>
      have hr : r k = 1 := by simpa using hlast
      change min delta (r k) = 1
      rw [hr, min_eq_right hd]
  have horder (i : ℕ) : t (i+1) ≤ t i := by
    cases i with
    | zero => exact min_le_left _ _
    | succ i => exact min_le_min_left _ (hdesc i)
  let g : ℕ → ℝ := fun i ↦ F i + (C i - Cstar)/t i
  have step (i : ℕ) (hi : i < K) :
      g (i+1) - g i ≤ (1-t (i+1)/t i)*Fstar := by
    have hj : t (i+1)*(F (i+1)-F i) ≤ C i-C (i+1) := by
      rw [hgain i hi]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hfees i hi)
    have hj' : F (i+1)-F i ≤ (C i-C (i+1))/t (i+1) :=
      (le_div_iff₀ (ht _)).2 (by linarith only [hj])
    have hseg : (C i-Cstar)/t (i+1) - (C i-Cstar)/t i ≤ (1-t (i+1)/t i)*Fstar := by
      by_cases hr : r i ≤ delta
      · have hv : t (i+1) = r i := min_eq_right hr
        exact interval_charge _ _ _ _ (ht _) (horder i) (by rw [hv]; exact hcap i hi)
      · have hx : t i = t (i+1) := by
          cases i with
          | zero =>
            change delta = min delta (r 0)
            rw [min_eq_left (le_of_not_ge hr)]
          | succ i =>
            change min delta (r i) = min delta (r (i+1))
            have hp := le_of_not_ge hr
            rw [min_eq_left (hp.trans (hdesc i)), min_eq_left hp]
        rw [hx, sub_self, div_self (ht _).ne', sub_self, zero_mul]
    dsimp only [g]
    simp only [sub_div] at hj' hseg ⊢
    linarith
  have hsum := sum_le_sum (s := range K) (fun i hi ↦
    show -((1-t (i+1)/t i)*Fstar) ≤ g i-g (i+1) by linarith [step i (mem_range.mp hi)])
  rw [sum_neg_distrib, ← sum_mul, sum_drop] at hsum
  let w : ℕ → ℝ := fun i ↦ 1/t i
  have hw := finite_charge K hK w (fun i ↦ one_div_pos.mpr (ht i))
  have ratio (i : ℕ) : w i / w (i+1) = t (i+1)/t i := by
    dsimp [w]; field_simp
  simp_rw [ratio] at hw
  have whole : w 0 / w K = 1/delta := by dsimp [w]; rw [hfirst, hend]; ring
  rw [whole] at hw
  have charged := mul_le_mul_of_nonneg_right hw hf
  dsimp only [g] at hsum
  rw [hfirst, hend, div_one] at hsum
  simp only [div_eq_mul_inv] at hsum charged ⊢
  linarith

/-- Composition with a scaled feasible weak-rounding inequality keeps the two LP coefficients
    separate and requires just positivity of the scale. -/
theorem compose (F C Fseed Cseed Fstar Cstar eta alpha delta charge : ℝ)
    (hd : 0 < delta)
    (hbase : delta*Fseed + Cseed ≤ (1+eta)*(delta*Fstar) + (alpha+eta)*Cstar)
    (haug : F + C ≤ Fseed + Cseed/delta + (1-1/delta)*Cstar + charge*Fstar) :
    F + C ≤ (1+eta+charge)*Fstar + (1+(alpha-1+eta)/delta)*Cstar := by
  apply haug.trans
  apply (le_of_mul_le_mul_left ?_ hd)
  field_simp [hd.ne']
  nlinarith [hbase]

end UFL.Augment
