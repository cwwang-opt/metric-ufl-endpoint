import Mathlib

/-! A linear-size grid eliminates the need for the algorithm to compute the
real endpoint, or even to know which scale works. Enumerate and take the
least true UFL cost among the resulting solutions. -/

namespace UFL.ScaleGrid
open Finset

def denom (K : ℕ) := 1000*K

def factor (K n : ℕ) : ℚ := n / (denom K : ℚ)

def candidates (K : ℕ) := Icc (denom K) (3*denom K)

theorem candidate_count (K : ℕ) : (candidates K).card = 2000*K+1 := by
  rw [candidates,Nat.card_Icc]
  unfold denom
  omega

/-- A mesh of spacing 1/(1000K) covers the required exponential window,
whose length is at least 1/(100K). The search algorithm never evaluates exp. -/
theorem covers (K : ℕ) (hK : 0 < K) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 47/100) :
    ∃ n ∈ candidates K, 1 ≤ factor K n ∧
      z + (3/100)/(K:ℝ) ≤ Real.log (factor K n : ℝ) ∧
      Real.log (factor K n : ℝ) ≤ z + (4/100)/(K:ℝ) := by
  let a := z + (3/100)/(K:ℝ)
  let b := z + (4/100)/(K:ℝ)
  let D : ℝ := denom K
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hkp : (0:ℝ) < K := by positivity
  have hd : D = 1000*(K:ℝ) := by simp [D,denom]
  have hdp : 0 < D := by rw [hd]; positivity
  have ha : 0 ≤ a := add_nonneg hz (by positivity)
  have hb : b ≤ 51/100 := by
    have ht : (4/100 : ℝ)/(K:ℝ) ≤ 4/100 := (div_le_iff₀ hkp).mpr (by nlinarith)
    dsimp [b]; linarith
  have hw : b-a = (1/100)/(K:ℝ) := by dsimp [a,b]; ring
  have hw0 : 0 ≤ b-a := by rw [hw]; positivity
  have hmesh : 1 / D ≤ b-a := by
    rw [hw,hd]
    field_simp
    <;> nlinarith
  have hea : 1 ≤ Real.exp a := by simpa using Real.exp_le_exp.mpr ha
  have hgap : Real.exp a + 1/D ≤ Real.exp b := by
    have h1 := Real.add_one_le_exp (b-a)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
    have h3 : Real.exp a * Real.exp (b-a) = Real.exp b := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3] at h2
    nlinarith only [hmesh,h2,mul_nonneg (sub_nonneg.mpr hea) hw0]
  have heb : Real.exp b ≤ 3 :=
    (Real.exp_le_exp.mpr (by linarith only [hb] : b ≤ 1)).trans Real.exp_one_lt_three.le
  let n := ⌈Real.exp a * D⌉₊
  have hlo : Real.exp a ≤ (n:ℝ)/D := (le_div_iff₀ hdp).mpr (Nat.le_ceil _)
  have hup : (n:ℝ)/D ≤ Real.exp a + 1/D := by
    apply (div_le_iff₀ hdp).mpr
    have ht := (Nat.ceil_lt_add_one (mul_nonneg (Real.exp_pos a).le hdp.le)).le
    calc
      (n:ℝ) ≤ Real.exp a*D + 1 := ht
      _ = _ := by field_simp
  have hhi := hup.trans hgap
  have hn : n ≤ 3*(denom K) := by
    have x := (div_le_iff₀ hdp).mp (hhi.trans heb)
    change (n:ℝ) ≤ 3*(denom K:ℝ) at x
    exact_mod_cast x
  have hcast : (factor K n : ℝ) = (n:ℝ)/D := by simp [factor,D]
  have hD1 : (1:ℝ) ≤ (factor K n : ℝ) := hcast ▸ hea.trans hlo
  have hloN : denom K ≤ n := by
    have hh := (one_le_div hdp).1 (hea.trans hlo)
    change (denom K:ℝ) ≤ (n:ℝ) at hh
    exact_mod_cast hh
  refine ⟨n, mem_Icc.mpr ⟨hloN,hn⟩, by exact_mod_cast hD1, ?_, ?_⟩
  · apply (Real.le_log_iff_exp_le (by linarith only [hD1])).mpr
    simpa only [hcast] using hlo
  · apply (Real.log_le_iff_le_exp (by linarith only [hD1])).mpr
    simpa only [hcast] using hhi

theorem select_best {K : ℕ} {S : Type*} (candidate : ℕ → S) (cost : S → ℚ)
    (B : ℝ) (good : ∃ n ∈ candidates K, (cost (candidate n) : ℝ) ≤ B) :
    ∃ n ∈ candidates K, (∀ k ∈ candidates K, cost (candidate n) ≤ cost (candidate k)) ∧
      (cost (candidate n) : ℝ) ≤ B := by
  obtain ⟨k,hk,hb⟩ := good
  obtain ⟨n,hn,hmin⟩ := (candidates K).exists_min_image (fun i => cost (candidate i)) ⟨k,hk⟩
  exact ⟨n,hn,hmin,(by exact_mod_cast hmin k hk : (cost (candidate n):ℝ) ≤ cost (candidate k)).trans hb⟩

def scan {S : Type*} (cost : S → ℚ) (start : S) : List S → S
  | [] => start
  | s::rest => scan cost (if cost s < cost start then s else start) rest

theorem scan_min {S : Type*} (cost : S → ℚ) (xs : List S) (start : S) :
    cost (scan cost start xs) ≤ cost start ∧ ∀ x ∈ xs, cost (scan cost start xs) ≤ cost x := by
  induction xs generalizing start with
  | nil => simp [scan]
  | cons x xs ih =>
    let first := if cost x < cost start then x else start
    obtain ⟨hx,hrest⟩ := ih first
    have hg : cost first ≤ cost x ∧ cost first ≤ cost start := by
      by_cases h : cost x < cost start
      · simpa only [first,ite_eq_left h] using And.intro (le_refl (cost x)) h.le
      · simpa only [first,ite_eq_right h] using And.intro (le_of_not_gt h) (le_refl (cost start))
    refine ⟨hx.trans hg.2,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact hx.trans hg.1
    · exact hrest _ h

end UFL.ScaleGrid
