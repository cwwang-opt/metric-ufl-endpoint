import UFL.OuterPolynomial

namespace UFL.OuterUniformTransfer
open UFL.PolynomialEnvelope UFL.OuterAssembly UFL.ExecPipeline

def fixed (m n base q : ℕ) :=
  let D := gridSize m
  let b := width m base
  finishLimit m n D b (accesses m n b) (layoutPrice m n D b) q

private theorem collapse (f : ℕ → ℕ) (q L y : ℕ) (h : f (q+0*L) ≤ y) : f q ≤ y := by
  simpa only [Nat.zero_mul,Nat.add_zero] using h

attribute [local irreducible] OuterAssembly.finishLimit OuterAssembly.layoutPrice
  OuterAssembly.width OuterAssembly.accesses

theorem uniform (f : Form) : ∃ K d : ℕ, ∀ m n base q : ℕ, m ≤ base → n ≤ base →
    q ≤ f.eval m n base → fixed m n base q ≤ K*(base+1)^d := by
  obtain ⟨K,d,h⟩ := OuterPolynomial.uniform f 0
  refine ⟨K,d,?_⟩
  intro m n base q hm hn hq
  let D := gridSize m
  let b := width m base
  let A := accesses m n b
  let L := layoutPrice m n D b
  let g := finishLimit m n D b A L
  have result : g (q+0*L) ≤ K*(base+1)^d := h m n base q 0 base hm hn le_rfl hq (Nat.zero_le 0)
  exact collapse g q L _ result

#print axioms UFL.OuterUniformTransfer.uniform
end UFL.OuterUniformTransfer
