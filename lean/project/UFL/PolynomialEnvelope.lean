import Mathlib.Algebra.Order.Ring.Nat
import Lean.Elab.Tactic.Omega

namespace UFL.PolynomialEnvelope

/-- A positive-coefficient polynomial in the input dimensions and the input bit length. -/
inductive Form where
  | facilities | customers | bits
  | lit (c : ℕ)
  | plus (p q : Form) | times (p q : Form) | power (p : Form) (k : ℕ)

instance (c : ℕ) : OfNat Form c := ⟨.lit c⟩
instance : Add Form := ⟨.plus⟩
instance : Mul Form := ⟨.times⟩
instance : Pow Form ℕ := ⟨.power⟩

def Form.eval (m n b : ℕ) : Form → ℕ
  | .facilities => m | .customers => n | .bits => b | .lit c => c
  | .plus p q => p.eval m n b + q.eval m n b
  | .times p q => p.eval m n b * q.eval m n b
  | .power p k => p.eval m n b ^ k

def Form.degree : Form → ℕ
  | .facilities | .customers | .bits => 1 | .lit _ => 0
  | .plus p q => max p.degree q.degree
  | .times p q => p.degree+q.degree
  | .power p k => p.degree*k

def Form.weight : Form → ℕ
  | .facilities | .customers | .bits => 1 | .lit c => c
  | .plus p q => p.weight+q.weight
  | .times p q => p.weight*q.weight
  | .power p k => p.weight^k

/-- One monomial with a uniform coefficient and exponent dominates each fixed schedule. -/
theorem bounded (p : Form) (m n b size : ℕ) (hm : m ≤ size) (hn : n ≤ size) (hb : b ≤ size) :
    p.eval m n b ≤ p.weight*(size+1)^p.degree := by
  induction p with
  | facilities => simpa [Form.eval,Form.weight,Form.degree] using hm.trans (Nat.le_succ size)
  | customers => simpa [Form.eval,Form.weight,Form.degree] using hn.trans (Nat.le_succ size)
  | bits => simpa [Form.eval,Form.weight,Form.degree] using hb.trans (Nat.le_succ size)
  | lit c => simp [Form.eval,Form.weight,Form.degree]
  | plus p q hp hq =>
    simp only [Form.eval,Form.weight,Form.degree,Nat.add_mul]
    apply Nat.add_le_add
    · exact hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)))
    · exact hq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)))
  | times p q hp hq =>
    simp only [Form.eval,Form.weight,Form.degree,Nat.pow_add]
    simpa only [Nat.mul_mul_mul_comm] using Nat.mul_le_mul hp hq
  | power p k hp =>
    simp only [Form.eval,Form.weight,Form.degree,Nat.pow_mul]
    simpa only [Nat.mul_pow] using Nat.pow_le_pow_left hp k

end UFL.PolynomialEnvelope
