import Mathlib.Tactic

/-! Finite-horizon regret bounds, including the projection onto the nonnegative integers. -/
namespace UFL.Regret

theorem coordinate_square (w x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
    ((w + x - y : ℕ) : ℚ)^2 ≤
    (w : ℚ)^2 + 2 * w * ((x : ℚ) - y) + 1 := by
  by_cases h : y ≤ w + x
  · rw [Nat.cast_sub h, Nat.cast_add]
    interval_cases x <;> interval_cases y <;> push_cast <;> nlinarith
  · have hw : w = 0 := by omega
    have hx' : x = 0 := by omega
    have hy' : y = 1 := by omega
    subst w; subst x; subst y; norm_num

theorem telescope (P C : ℕ → ℚ) (B μ O k : ℚ) (hP : P 0 = 0) (hC : C 0 = 0)
    (step : ∀ t, B * P (t+1) + 2 * μ * (C (t+1) - C t)
      ≤ B * P t + 2 * μ * O + B * k) (t : ℕ) :
    B * P t + 2 * μ * C t ≤ t * (2 * μ * O + B * k) := by
  induction t with
  | zero => simp [hP,hC]
  | succ t ih =>
    have h := step t
    push_cast
    linarith

theorem coordinate_cap {B μ O k C P T W w : ℚ}
    (hB : 0 < B) (hμ : 0 ≤ μ) (hOB : O ≤ B) (hC : 0 ≤ C)
    (hT : 0 ≤ T) (hW : 0 ≤ W) (hPw : w^2 ≤ P)
    (hm : B*P + 2*μ*C ≤ T*(2*μ*O+B*k))
    (hTW : T*(2*μ+k) ≤ W^2) : w ≤ W := by
  have hO : T * (2*μ*O + B*k) ≤ T * (2*μ*B + B*k) := by
    gcongr
  have hc : 0 ≤ 2*μ*C := by positivity
  have hP : P ≤ T*(2*μ+k) := by
    by_contra! hh
    have hd := mul_pos hB (sub_pos.mpr hh)
    linarith only [hd,hm,hO,hc]
  have hw := hPw.trans (hP.trans hTW)
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < w+W by linarith)]

def scale (m n : ℕ) : ℕ := 10000*(m+1)*(n+1)
def charge (m n : ℕ) : ℕ := (m*n+1)*scale m n
def precision (m n : ℕ) : ℕ := (m+1)*scale m n
def cap (m n : ℕ) : ℕ := (m*n+1+2*charge m n)*precision m n
def horizon (m n : ℕ) : ℕ := cap m n*precision m n

theorem schedule (m n : ℕ) :
    0 < charge m n ∧ 0 < precision m n ∧ 0 < horizon m n ∧
    (horizon m n : ℚ)*(2*charge m n+m*n) ≤ (cap m n : ℚ)^2 ∧
    (n:ℚ)*((m*n)/(2*charge m n) + m / precision m n)
      ≤ 1/(1000*(m+1)) := by
  have hs : 0 < scale m n := by dsimp [scale]; positivity
  have hc : 0 < charge m n := by dsimp [charge]; positivity
  have hq : 0 < precision m n := by dsimp [precision]; positivity
  have ht : 0 < horizon m n := Nat.mul_pos (Nat.mul_pos (by omega) hq) hq
  refine ⟨hc,hq,ht,?_,?_⟩
  · dsimp [horizon,cap]
    push_cast
    nlinarith [sq_nonneg (precision m n : ℚ),sq_nonneg ((precision m n : ℚ)*(m:ℚ)*(n:ℚ)),
      mul_nonneg (sq_nonneg (precision m n : ℚ)) (show 0 ≤ (m:ℚ)*n+1+2*charge m n by positivity)]
  · have hs' : 0 < (scale m n : ℚ) := by exact_mod_cast hs
    have hc' : 0 < (charge m n : ℚ) := by exact_mod_cast hc
    have hq' : 0 < (precision m n : ℚ) := by exact_mod_cast hq
    have e₁ : (m:ℚ)*n/(2*charge m n) ≤ 1 / scale m n := by
      rw [div_le_div_iff₀ (by positivity) hs']
      dsimp [charge]; push_cast; nlinarith [mul_nonneg (show 0≤(m:ℚ)*n by positivity) hs'.le]
    have e₂ : (m:ℚ)/precision m n ≤ 1/scale m n := by
      rw [div_le_div_iff₀ hq' hs']
      dsimp [precision]; push_cast; nlinarith
    calc
      _ ≤ (n:ℚ)*(1/scale m n + 1/scale m n) := by gcongr
      _ ≤ _ := by
        dsimp [scale]; push_cast
        field_simp
        nlinarith [show 0 ≤ (m:ℚ)*n by positivity]

end UFL.Regret
