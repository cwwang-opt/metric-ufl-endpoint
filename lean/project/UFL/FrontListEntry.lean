import UFL.FrontListPolynomial
import UFL.BitReceipt

namespace UFL.FrontListEntry
open UFL.DensePipeline UFL.RationalProblem UFL.BitEndpointCore UFL.ExecPipeline
variable {m n : ℕ}

def charge (m n b : ℕ) :=
  RegretBinarySolve.allowance m n b+FrontListPrepare.allowance m n (Regret.outputBits m n) b

structure Package {A : Type} (expected : A) (good : A → Prop) (rows : (x : A) → good x → Type)
    (budget : ℕ) where
  fraction : A
  same : fraction=expected
  feasible : good fraction
  table : rows fraction feasible
  cells : ℕ
  limited : cells ≤ budget

abbrev Result (p : Instance m n) (hm : 0 < m) (hn : 0 < n) (b : ℕ) :=
  Package (Regret.arraySolve p.fee p.d p.fee0 p.d0 ⟨0,hm⟩)
    (fun z => LPMatrix.feasible (EndToEnd.vector z))
    (fun z hv => FrontListPrepare.Result p (EndToEnd.vector z) hv hm hn
      (FrontListPrepare.allowance m n (Regret.outputBits m n) b)) (charge m n b)

@[noinline] def execute (t : Table m n) (hm : 0 < m) (hn : 0 < n) :
    Result t.problem hm hn (DenseSize.size t) := by
  let p := t.problem
  let i : Fin m := ⟨0,hm⟩
  let b := DenseSize.size t
  obtain ⟨_,_,hf,hd⟩ := DenseSize.covers t (Or.inr hm)
  let z := RegretBinarySolve.solve p.fee p.d p.fee0 p.d0 i b hf hd
  let hv := valid p i z.value z.correct
  let out := FrontListPrepare.build p hm hn (EndToEnd.vector z.value) hv (Regret.outputBits m n) b
    (openings p i z.value z.correct) hd
  exact ⟨z.value,z.correct,hv,out,z.cells+out.cells,Nat.add_le_add z.limited out.limited⟩

theorem dense : ∃ C k : ℕ, ∀ {m n : ℕ} (t : Table m n) (hm : 0 < m) (hn : 0 < n),
    (execute t hm hn).cells ≤ C*(DenseSize.size t+1)^k := by
  obtain ⟨C,k,h⟩ := FrontListPolynomial.uniform
  refine ⟨C,k,?_⟩
  intro m n t hm hn
  obtain ⟨a,b,_,_⟩ := DenseSize.covers t (Or.inr hm)
  exact (execute t hm hn).limited.trans (h m n _ _ a b le_rfl)

#print axioms execute
#print axioms dense

end UFL.FrontListEntry
