import UFL.WordAddresses
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace UFL.OuterPrice

def capacity (layout binary visits height : ℕ) := layout+binary+visits+4*(height+2)
theorem height_le (layout binary visits height : ℕ) : 4*(height+2)≤capacity layout binary visits height := by
  unfold capacity; omega
theorem layout_le (layout binary visits height : ℕ) : layout≤capacity layout binary visits height := by
  unfold capacity; omega
theorem binary_le (layout binary visits height : ℕ) : binary≤capacity layout binary visits height := by
  unfold capacity; omega
theorem visits_le (layout binary visits height : ℕ) : visits≤capacity layout binary visits height := by
  unfold capacity; omega

def storePrice (N : ℕ) := 16*(N+1)^4

/-- Covers a quadratic batch, including conversion of the binary addresses
    and the complete emitted tape after every individual access. -/
theorem store_batch (N M W K : ℕ) (hm : M≤N) (hw : W≤N) (hk : K≤N)
    (ops : List WordStore.BinaryRequest) (s : List WordStore.Word) (cap : s.length=M)
    (stored : ∀ w∈s,w.length ≤ W) (indices : ∀ r∈ops,r.address.length ≤ K ∧ BinaryWords.val r.address < M)
    (writes : ∀ r∈ops,∀ w∈r.write,w.length≤W) (count : ops.length≤N^2) :
    (WordStore.runBinary ops (WordStore.wire s)).ticks ≤ storePrice N := by
  obtain ⟨_,_,_,_,_,h⟩ := WordStore.binary_execution_bound M W K ops s cap stored indices writes
  apply h.trans
  calc
    ops.length*((K*(3*M+3)+1)+(4*(M*(W+1))+2*W+1)) ≤
      N^2*((N*(3*N+3)+1)+(4*(N*(N+1))+2*N+1)) := by gcongr
    _ ≤ storePrice N := by unfold storePrice; ring_nf; omega

#print axioms store_batch
end UFL.OuterPrice
