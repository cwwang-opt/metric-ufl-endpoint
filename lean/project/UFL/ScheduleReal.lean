import Mathlib
import UFL.Complexity

/-! Connect the actual integer schedule to the real error budget. The tail
estimate uses Bernoulli's inequality and needs no numerical logarithms. -/
namespace UFL.ScheduleReal
open UFL.Complexity

theorem bern_lower (a : ℝ) (ha : 0 ≤ a) (k : ℕ) : 1+(k:ℝ)*a ≤ (1+a)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    have hh := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+a)
    nlinarith only [hh,mul_nonneg (Nat.cast_nonneg k) (sq_nonneg a)]

theorem one_block (d : ℕ) (hd : 0 < d) : (1-1/(d:ℝ))^d ≤ 1/2 := by
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  let a := 1/(d:ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; exact (div_le_one hdp).mpr hd1
  have hda : (d:ℝ)*a=1 := by dsimp [a]; field_simp
  have hp := bern_lower a ha d
  rw [hda] at hp
  have h0 : 0 ≤ (1-a)^d := pow_nonneg (sub_nonneg.mpr ha1) _
  have hprod : ((1-a)*(1+a))^d ≤ 1 :=
    pow_le_one₀ (mul_nonneg (sub_nonneg.mpr ha1) (by linarith)) (by nlinarith [sq_nonneg a])
  rw [mul_pow] at hprod
  have hmul := mul_le_mul_of_nonneg_left hp h0
  change (1-a)^d ≤ 1/2
  linarith

theorem tail (d L : ℕ) (hd : 0 < d) : (1-1/(d:ℝ))^(L*d) ≤ 1/(2:ℝ)^L := by
  have hh := one_block d hd
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have hone : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hnon := pow_nonneg (sub_nonneg.mpr ((div_le_one hdp).mpr hone)) d
  rw [Nat.mul_comm, pow_mul]
  calc
    _ ≤ ((1:ℝ)/2)^L := pow_le_pow_left₀ hnon hh L
    _ = _ := by rw [div_pow,one_pow]

/-- Actual analytic discretization in the ideal graph path already spends
less than one eighth of the prescribed tolerance. -/
theorem error_budget_sharp (m U : ℕ) (hm : 1 ≤ m) (hU : 1 ≤ U) :
    let d := stepDen m U
    let T := rounds m U
    let g := 1/(grid m U:ℝ)
    let s := 1/(d:ℝ)
    5*(grid m U:ℝ)*(1-s)^T+
      T*(s*g+(6+4*(m:ℝ))*s^2) ≤ 11/(100*(U:ℝ)) := by
  let D := grid m U
  let L := horizon m U
  let d := stepDen m U
  have hD : (0:ℝ) < D := by
    dsimp [D,grid,side]
    positivity
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have hU' : (0:ℝ) < U := by exact_mod_cast hU
  have hm' : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hd : (d:ℝ) = 100*U*(m+2)*(L+1) := by simp [d,stepDen,L]
  have hd' : (0:ℝ) < d := by rw [hd]; positivity
  have hg : 100*(U:ℝ)*(L+1) ≤ D := by exact_mod_cast grid_drift_budget m U hm
  have hc : 100*(U:ℝ)*D ≤ (2:ℝ)^L := by exact_mod_cast completion_budget m U hm
  have ht := tail d L (by exact_mod_cast hd')
  have aa : 5*D*(1-1/(d:ℝ))^(L*d) ≤ 1/(20*(U:ℝ)) := by
    apply (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ)≤5*D)).trans
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have bb : (L:ℝ)/D ≤ 1/(100*(U:ℝ)) := by
    apply (div_le_div_iff₀ hD (by positivity)).mpr
    nlinarith
  have cc : (L:ℝ)*(6+4*(m:ℝ))/d ≤ 1/(20*(U:ℝ)) := by
    apply (div_le_div_iff₀ hd' (by positivity)).mpr
    rw [hd]
    apply sub_nonneg.mp
    ring_nf
    positivity
  change 5*(D:ℝ)*(1-1/(d:ℝ))^(L*d) + ((L*d:ℕ):ℝ)*
     ((1/(d:ℝ))*(1/(D:ℝ))+(6+4*(m:ℝ))*(1/(d:ℝ))^2) ≤ _
  rw [Nat.cast_mul]
  have hx : (L:ℝ)*d*((1/(d:ℝ))*(1/(D:ℝ))+(6+4*(m:ℝ))*(1/(d:ℝ))^2) =
      L/D+(L:ℝ)*(6+4*(m:ℝ))/d := by field_simp
  rw [hx]
  have htot : 1/(20*(U:ℝ))+1/(100*(U:ℝ))+1/(20*(U:ℝ)) ≤ 11/(100*(U:ℝ)) := by
    field_simp <;> nlinarith
  linarith only [aa,bb,cc,htot]

theorem error_budget (m U : ℕ) (hm : 1 ≤ m) (hU : 1 ≤ U) :
    let d := stepDen m U
    let T := rounds m U
    let g := 1/(grid m U:ℝ)
    let s := 1/(d:ℝ)
    5*(grid m U:ℝ)*(1-s)^T+
      T*(s*g+(6+4*(m:ℝ))*s^2) ≤ 1/(8*(U:ℝ)) := by
  apply (error_budget_sharp m U hm hU).trans
  have hu : (0:ℝ)<U := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  linarith

end UFL.ScheduleReal
