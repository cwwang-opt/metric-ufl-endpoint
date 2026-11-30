import UFL.PolynomialEnvelope

/-! Interpret one arithmetic cost expression as a natural number, a formal
    polynomial, or a pair consisting of a value and its proved majorant. -/
namespace UFL.CostCircuit
open UFL.PolynomialEnvelope

class Algebra (R : Type) where
  literal : ℕ → R
  plus : R → R → R
  times : R → R → R
  power : R → ℕ → R

instance : Algebra ℕ := ⟨id,Nat.add,Nat.mul,Nat.pow⟩
instance : Algebra Form := ⟨Form.lit,Form.plus,Form.times,Form.power⟩

structure Estimate (m n b : ℕ) where
  value : ℕ
  expression : Form
  sound : value ≤ expression.eval m n b

instance {m n b : ℕ} : Algebra (Estimate m n b) where
  literal x := ⟨x,.lit x,le_rfl⟩
  plus x y := ⟨x.value+y.value,x.expression+y.expression,Nat.add_le_add x.sound y.sound⟩
  times x y := ⟨x.value*y.value,x.expression*y.expression,Nat.mul_le_mul x.sound y.sound⟩
  power x k := ⟨x.value^k,x.expression^k,Nat.pow_le_pow_left x.sound k⟩

end UFL.CostCircuit
