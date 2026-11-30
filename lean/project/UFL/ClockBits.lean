import UFL.RatHeight
import UFL.NumericSchedule

/-! Fixed polynomial heights for the actual variable-order Taylor coefficients,
    the clipped clock power and all coefficients passed to a physical stage. -/

namespace UFL.ClockBits

open Finset UFL.ScoreBits UFL.RatHeight UFL.Precision UFL.ClockCoefficients

def termBits (n b : ℕ) := n*b+n*n+n+2
def seriesBits (n b : ℕ) := n*(termBits n b+1)
def coeffBits (n b : ℕ) := 2*seriesBits n b+b+8

private theorem integer_shift (k j n : ℕ) (hk : k ≤ n) (hj : j ≤ 2) :
    Fits (((k+j : ℕ):ℚ)) (n+2) := by
  apply nat_fits
  exact Nat.le_trans (by omega : k+j ≤ n+2) (Nat.le_of_lt Nat.lt_two_pow_self)

theorem moment_term_fits (x : ℚ) (k j n b : ℕ) (hx : Fits x b) (hk : k ≤ n) (hj : j ≤ 2) :
    Fits (x^k / ((k.factorial:ℚ) * ((k+j:ℕ):ℚ))) (termBits n b) := by
  apply fits_mono (div_fits (pow_fits hx k) (mul_fits (factorial_fits k) (integer_shift k j n hk hj)))
  have h₁ := Nat.mul_le_mul_right b hk
  have h₂ := Nat.mul_le_mul hk hk
  unfold termBits; omega

theorem exp_fits (n b : ℕ) (u : ℚ) (hu : Fits u b) : Fits (expRat n u) (seriesBits n b) := by
  have h (k : ℕ) (hk : k ∈ range n) : Fits (u^k/(k.factorial:ℚ)) (termBits n b) := by
    have hl := (Finset.mem_range.mp hk).le
    apply fits_mono (div_fits (pow_fits hu k) (factorial_fits k))
    have h₁ := Nat.mul_le_mul_right b hl
    have h₂ := Nat.mul_le_mul hl hl
    unfold termBits; omega
  simpa [expRat,seriesBits] using sum_fits (range n) _ (termBits n b) h

theorem moment_fits (n b j : ℕ) (u : ℚ) (hu : Fits u b) (hj : j ≤ 2) :
    Fits (∑ k ∈ range n, (-u)^k/((k.factorial:ℚ)*((k:ℚ)+j))) (seriesBits n b) := by
  have ht (k : ℕ) (hk : k ∈ range n) :=
    moment_term_fits (-u) k j n b (neg_fits hu) (Finset.mem_range.mp hk).le hj
  simp only [Nat.cast_add] at ht
  simpa [seriesBits] using sum_fits (range n) _ _ ht

theorem a_fits (n b : ℕ) (u : ℚ) (hu : Fits u b) : Fits (aRat n u) (seriesBits n b+4) := by
  have h₂ : Fits (2:ℚ) 1 := by unfold Fits; decide
  have h₃ : Fits (3:ℚ) 2 := by unfold Fits; decide
  have hm := moment_fits n b 1 u hu (by decide)
  simp only [Nat.cast_one] at hm
  apply fits_mono (sub_fits h₃ (mul_fits h₂ hm)); omega

theorem p_fits (n b : ℕ) (u : ℚ) (hu : Fits u b) : Fits (pMoment n u) (seriesBits n b) := by
  simpa [pMoment] using moment_fits n b 2 u hu (by decide)

theorem clock_fits (n r b : ℕ) (s : ℚ) (hs : Fits s b) :
    Fits (clockRat n r s) (r*seriesBits n b) := by
  have h : Fits (min 1 (max 0 (expRat n (-s)))) (seriesBits n b) := by
    rcases le_total 1 (max 0 (expRat n (-s))) with hm | hm
    · rw [min_eq_left hm]; exact one_b _
    · rw [min_eq_right hm]
      rcases le_total 0 (expRat n (-s)) with hz | hz
      · rw [max_eq_right hz]; exact exp_fits n b _ (neg_fits hs)
      · rw [max_eq_left hz]; exact zero_b _
  exact pow_fits h r

theorem coeffs_fits (n b : ℕ) (c : ℚ) (hc : Fits c b) :
    Fits (slope n c) (coeffBits n b) ∧ Fits (intercept n c) (coeffBits n b) ∧
      Fits (taper n c) (coeffBits n b) := by
  have h₂ : Fits (2:ℚ) 1 := by unfold Fits; decide
  have hs : Fits (slope n c) (1+seriesBits n b) := mul_fits h₂ (p_fits n b c hc)
  have hi := sub_fits (a_fits n b c hc) (mul_fits hc hs)
  refine ⟨fits_mono hs (by unfold coeffBits; omega),fits_mono hi (by unfold coeffBits; omega),?_⟩
  unfold taper
  rcases le_total (1/2:ℚ) (max (1/8) (pMoment n c)) with hm | hm
  · rw [min_eq_left hm]
    have hhalf : Fits (1/2:ℚ) 1 := by unfold Fits; decide +kernel
    exact fits_mono hhalf (by unfold coeffBits; omega)
  · rw [min_eq_right hm]
    rcases le_total (1/8:ℚ) (pMoment n c) with hz | hz
    · rw [max_eq_right hz]; exact fits_mono (p_fits n b c hc) (by unfold coeffBits; omega)
    · rw [max_eq_left hz]
      have heighth : Fits (1/8:ℚ) 3 := by unfold Fits; decide +kernel
      exact fits_mono heighth (by unfold coeffBits; omega)

/-- Substitution of the specified schedule is a composition of explicit
    polynomials in the horizon, inverse precision and input height. -/
theorem schedule_fits (U T r b : ℕ) (s : ℚ) (hs : Fits s b) (hr : r ≤ T) :
    let n := UFL.NumericSchedule.degree U T
    let c := clockRat n r s
    let bound := coeffBits n (T*seriesBits n b)
    Fits (slope n c) bound ∧ Fits (intercept n c) bound ∧ Fits (taper n c) bound := by
  dsimp only
  apply coeffs_fits
  exact fits_mono (clock_fits _ _ _ _ hs) (Nat.mul_le_mul_right _ hr)

/-! An arithmetic-counter implementation for the two types of Taylor series.
    Linear repeated multiplication is sufficient for a polynomial guarantee. -/

def countedPower (x : ℚ) : ℕ → ℚ × ℕ
  | 0 => (1,0)
  | k+1 => let prev := countedPower x k; (prev.1*x,prev.2+1)

def countedFact : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | k+1 => let prev := countedFact k; ((k+1)*prev.1,prev.2+1)

theorem counted_power (x : ℚ) (k : ℕ) : countedPower x k = (x^k,k) := by
  induction k with | zero => simp [countedPower] | succ k ih => simp [countedPower,ih,pow_succ]

theorem counted_fact (k : ℕ) : countedFact k = (k.factorial,k) := by
  induction k with | zero => simp [countedFact] | succ k ih => simp [countedFact,ih,Nat.factorial_succ]

/-- `none` denotes exponential terms; `some j` uses a shifted integral moment. -/
def taylorEval (x : ℚ) (shift : Option ℕ) : ℕ → ℚ × ℕ
  | 0 => (0,0)
  | k+1 =>
    let base := taylorEval x shift k
    let p := countedPower x k
    let f := countedFact k
    match shift with
    | none => (base.1+p.1/f.1,base.2+p.2+f.2+2)
    | some j => (base.1+p.1/((f.1:ℚ)*(k+j)),base.2+p.2+f.2+4)

theorem exp_eval (x : ℚ) (n : ℕ) : taylorEval x none n = (expRat n x,n*(n+1)) := by
  induction n with
  | zero => simp [taylorEval,expRat]
  | succ n ih =>
    simp only [taylorEval,ih,counted_power,counted_fact,expRat,Finset.sum_range_succ,
      Prod.mk.injEq,true_and]
    ring

theorem shifted_eval (x : ℚ) (j n : ℕ) : taylorEval x (some j) n =
    (∑ k ∈ range n, x^k/((k.factorial:ℚ)*((k:ℚ)+j)),n*(n+3)) := by
  induction n with
  | zero => simp [taylorEval]
  | succ n ih =>
    simp only [taylorEval,ih,counted_power,counted_fact,Finset.sum_range_succ,
      Prod.mk.injEq,true_and]
    ring

theorem p_eval (x : ℚ) (n : ℕ) : taylorEval (-x) (some 2) n = (pMoment n x,n*(n+3)) := by
  simpa [pMoment] using shifted_eval (-x) 2 n

theorem a_eval (x : ℚ) (n : ℕ) :
    (3-2*(taylorEval (-x) (some 1) n).1,(taylorEval (-x) (some 1) n).2+2) =
      (aRat n x,n*(n+3)+2) := by simp [shifted_eval,aRat]

end UFL.ClockBits
