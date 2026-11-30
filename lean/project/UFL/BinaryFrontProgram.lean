import UFL.BitReceipt
import UFL.RegretBinarySolve
import UFL.BinaryPreparing

/-! A materialized fraction and the grid computed from that very fraction.
    Equality to the two specifications is stored only in proof fields. -/
namespace UFL.BinaryFrontProgram
open UFL.DensePipeline UFL.RationalProblem UFL.ExecPipeline UFL.BitEndpointCore
variable {m n : ℕ}

def limit (m n b : ℕ) :=
  RegretBinarySolve.allowance m n b+BinaryPreparing.allowance m n (Regret.outputBits m n) b

structure Package {α : Type} (expected : α) (good : α → Prop) (β : α → Type)
    (assemble : (x : α) → good x → β x) (budget : ℕ) where
  fraction : α
  same : fraction=expected
  feasible : good fraction
  input : β fraction
  prepared : input=assemble fraction feasible
  cells : ℕ
  limited : cells ≤ budget

abbrev Result (p : Instance m n) (hm : 0 < m) (hn : 0 < n) (budget : ℕ) :=
  Package (Regret.arraySolve p.fee p.d p.fee0 p.d0 ⟨0,hm⟩)
    (fun z ↦ LPMatrix.feasible (EndToEnd.vector z)) (fun z ↦ Prepared p (EndToEnd.vector z))
    (fun z hv ↦ prepare p (EndToEnd.vector z) hv hm hn) budget

@[noinline] def execute (t : Table m n) (hm : 0 < m) (hn : 0 < n) :
    Result t.problem hm hn (limit m n (DenseSize.size t)) := by
  let p := t.problem
  let i : Fin m := ⟨0,hm⟩
  let b := DenseSize.size t
  obtain ⟨_,_,hf,hd⟩ := DenseSize.covers t (Or.inr hm)
  let z := RegretBinarySolve.solve p.fee p.d p.fee0 p.d0 i b hf hd
  let v := EndToEnd.vector z.value
  let hv := valid p i z.value z.correct
  let prep := BinaryPreparing.build p hm hn v hv (Regret.outputBits m n) b (openings p i z.value z.correct) hd
  exact ⟨z.value,z.correct,hv,prep.value,prep.correct,z.cells+prep.cells,Nat.add_le_add z.limited prep.limited⟩

theorem execute_spec (t : Table m n) (hm : 0 < m) (hn : 0 < n) :
    let r := execute t hm hn
    r.fraction=Regret.arraySolve t.problem.fee t.problem.d t.problem.fee0 t.problem.d0 ⟨0,hm⟩ ∧
    r.input=prepare t.problem (EndToEnd.vector r.fraction) r.feasible hm hn ∧
    r.cells ≤ limit m n (DenseSize.size t) := ⟨(execute t hm hn).same,(execute t hm hn).prepared,(execute t hm hn).limited⟩

#print axioms execute_spec
end UFL.BinaryFrontProgram
