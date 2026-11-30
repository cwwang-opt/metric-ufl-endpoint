import UFL.OuterUniformTransfer
import UFL.OuterPrice

namespace UFL.OuterCost
open UFL.PolynomialEnvelope UFL.OuterAssembly UFL.ExecPipeline

def central (k d : ℕ) : Form := Form.lit k*(Form.bits+1)^d

def each (z : Form) : Form :=
  let m := Form.facilities
  let n := Form.customers
  let D := UniformBudget.polyRunBudgetGridCap m (UniformBudget.polyPrepParamsInverse m)
  let b := OuterPolynomial.dataWidth m .bits
  let A := OuterPolynomial.reads m n b
  let L := OuterPolynomial.layout m n D b
  m*OuterPolynomial.scalar b A 5+(m+1)*L+z+z*(16*(L+z+z+4*(InputEnvelope.roundWidth m n .bits+2)+1)^4)

def cap (m n base D C V : ℕ) :=
  let b := width m base
  let A := accesses m n b
  let L := layoutPrice m n D b
  let H := InputEnvelope.scheduledWidth m n base
  m*OuterWord.budget b A 5+(m+1)*L+C+V*OuterPrice.storePrice (OuterPrice.capacity L C V H)

def total (m n base C V : ℕ) :=
  OuterUniformTransfer.fixed m n base (cap m n base (gridSize m) C V)

private theorem cap_mono (m unit L G C V H W Z : ℕ) (hl : L ≤ G) (hc : C ≤ Z)
    (hv : V ≤ Z) (hw : H ≤ W) :
    m*unit+(m+1)*L+C+V*(16*(L+C+V+4*(H+2)+1)^4) ≤
    m*unit+(m+1)*G+Z+Z*(16*(G+Z+Z+4*(W+2)+1)^4) := by gcongr

def evalEach (m n base Z : ℕ) :=
  let G := RunBudget.gridCap m (PrepParams.inverse m)
  let b := width m base
  let L := layoutPrice m n G b
  let W := (InputEnvelope.roundWidth .facilities .customers .bits).eval m n base
  m*OuterWord.budget b (accesses m n b) 5+(m+1)*L+Z+Z*(16*(L+Z+Z+4*(W+2)+1)^4)

theorem each_eq (z : Form) (m n base : ℕ) :
    (each z).eval m n base = evalEach m n base (z.eval m n base) := rfl

theorem cap_bound (m n base C V : ℕ) (z : Form) (hz : C+V ≤ z.eval m n base) :
    cap m n base (gridSize m) C V ≤ (each z).eval m n base := by
  rw [each_eq]
  exact cap_mono m _ _ _ C V _ _ _ (OuterPolynomial.layout_mono m n _ (Complexity.grid_polynomial ..))
    ((Nat.le_add_right C V).trans hz) ((Nat.le_add_left V C).trans hz) (InputEnvelope.round_bound m n base)

theorem polynomial (k e : ℕ) : ∃ K d : ℕ,∀ m n base C V : ℕ,
    m ≤ base → n ≤ base → C+V ≤ k*(base+1)^e → total m n base C V ≤ K*(base+1)^d := by
  let z := central k e
  obtain ⟨K,d,h⟩ := OuterUniformTransfer.uniform (each z)
  refine ⟨K,d,?_⟩
  intro m n base C V hm hn hz
  exact h m n base _ hm hn (cap_bound m n base C V z hz)

#print axioms polynomial
end UFL.OuterCost
