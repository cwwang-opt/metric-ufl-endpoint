import UFL.Augment
import UFL.Scalar

/-! # Combining a scaled weak solution with a finite augmentation trace -/

namespace UFL.Augment

/-- The scaled weak comparator inequality and a finite greedy trace imply the claimed explicit
    endpoint improvement for every nonnegative facility/connection cost split. Here the scale
    is any positive value with log in the rational interval from the manuscript. -/
theorem trace_endpoint (K : ℕ) (hK : 0 < K) (delta : ℝ) (hd : 1 ≤ delta)
    (F C r : ℕ → ℝ) (Fstar Cstar z : ℝ) (hf : 0 ≤ Fstar) (hc : 0 ≤ Cstar)
    (hmin : ∀ i, 1 ≤ r i) (hdesc : ∀ i, r (i+1) ≤ r i) (hlast : r (K-1) = 1)
    (hfees : ∀ i < K, 0 ≤ F (i+1)-F i)
    (hgain : ∀ i < K, C i - C (i+1) = r i * (F (i+1)-F i))
    (hcap : ∀ i < K, C i - Cstar ≤ r i * Fstar)
    (hbase : delta*F 0 + C 0 ≤ (1+(1/1000)/(K:ℝ))*(delta*Fstar) +
      ((1+2/Real.exp 1)+(1/1000)/(K:ℝ))*Cstar)
    (hroot : (1+z) = 1 + 2*Real.exp (-(1+z)))
    (hlo : z + (3/100)/(K:ℝ) ≤ Real.log delta)
    (hhi : Real.log delta ≤ z + (4/100)/(K:ℝ)) :
    F K + C K ≤ (1+z-(1/200)/(K:ℝ)) * (Fstar+Cstar) := by
  have hdp : 0 < delta := lt_of_lt_of_le zero_lt_one hd
  have aug := greedy_moves K hK delta hd F C r Fstar Cstar hf hmin hdesc hlast hfees hgain hcap
  have hzid : z = 2*Real.exp (-(1+z)) := by linarith
  have heq : z * Real.exp (1+z) = 2 := by
    calc
      z * _ = (2*Real.exp (-(1+z))) * Real.exp (1+z) := congrArg (· * Real.exp (1+z)) hzid
      _ = 2 := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  obtain ⟨hzlo, hzhi⟩ := UFL.Scalar.root_bracket heq
  have halpha := UFL.Scalar.connection_identity heq
  have combined := compose (F K) (C K) (F 0) (C 0) Fstar Cstar
    ((1/1000)/(K:ℝ)) (1+2/Real.exp 1) delta _ hdp hbase aug
  rw [charge_log_form delta (K:ℝ) hdp, halpha] at combined
  have hnat : 1 ≤ K := hK
  have hpos : (1:ℝ) ≤ K := by exact_mod_cast hnat
  obtain ⟨opn, conn⟩ := UFL.Scalar.endpoints (K:ℝ) z (Real.log delta) hpos
    hzlo.le hzhi.le hlo hhi
  rw [Real.exp_log hdp] at conn
  have hw := add_le_add (mul_le_mul_of_nonneg_right opn hf)
    (mul_le_mul_of_nonneg_right conn hc)
  exact combined.trans (by simpa [mul_add] using hw)

end UFL.Augment
