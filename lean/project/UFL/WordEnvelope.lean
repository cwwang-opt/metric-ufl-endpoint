import UFL.WordAddresses
import UFL.CostCircuit
import UFL.DenseSize

namespace UFL.WordEnvelope
open UFL.WordStore UFL.PolynomialEnvelope UFL.DensePipeline

def formula (slots field bits calls : Form) : Form :=
  calls*((bits*(3*slots+3)+1)+(4*(slots*(field+1))+2*field+1))

theorem lift {m n b M W K L : ℕ} (slots field bits calls : Form)
    (hM : M ≤ slots.eval m n b) (hW : W ≤ field.eval m n b)
    (hK : K ≤ bits.eval m n b) (hL : L ≤ calls.eval m n b) :
    L*((K*(3*M+3)+1)+(4*(M*(W+1))+2*W+1)) ≤ (formula slots field bits calls).eval m n b := by
  change _ ≤ calls.eval m n b*((bits.eval m n b*(3*slots.eval m n b+3)+1)+
    (4*(slots.eval m n b*(field.eval m n b+1))+2*field.eval m n b+1))
  gcongr

/-- One coefficient and one degree suffice for the entire read/write replay,
    including encoding its cursors from binary. The store and requests may be
    different on every input. -/
theorem for_table (slots field bits calls : Form) :
    ∃ C k : ℕ, ∀ {m n : ℕ} (t : Table m n) (h : n=0 ∨ 0 < m)
      (M W K : ℕ) (ops : List BinaryRequest) (s : List Word),
      let b := DenseSize.size t
      M ≤ slots.eval m n b → W ≤ field.eval m n b → K ≤ bits.eval m n b → ops.length ≤ calls.eval m n b →
      s.length=M → (∀ w∈s,w.length ≤ W) →
      (∀ r∈ops,r.address.length ≤ K ∧ BinaryWords.val r.address < M) →
      (∀ r∈ops,∀ w∈r.write,w.length ≤ W) →
      ∃ a f, Legal M W (ops.map decodeRequest) s a f ∧
        (runBinary ops (wire s)).answers=a ∧ (runBinary ops (wire s)).finalTape=wire f ∧
        (runBinary ops (wire s)).ticks ≤ C*(b+1)^k := by
  let P := formula slots field bits calls
  refine ⟨P.weight,P.degree,?_⟩
  intro m n t h M W K ops s b hM hW hK hL cap hs ids writes
  obtain ⟨a,f,hf,ha,ht,hc⟩ := binary_execution_bound M W K ops s cap hs ids writes
  obtain ⟨hm,hn,_,_⟩ := DenseSize.covers t h
  exact ⟨a,f,hf,ha,ht,hc.trans ((lift slots field bits calls hM hW hK hL).trans
    (bounded P m n b b hm hn le_rfl))⟩

#print axioms for_table
end UFL.WordEnvelope
