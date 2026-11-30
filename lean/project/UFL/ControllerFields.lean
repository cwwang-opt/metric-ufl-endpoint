import UFL.RationalStorage
import UFL.RunHeights

/-! A concrete address for every numerical field and membership bit of the
    bounded controller, including the entire directed marginal matrix. -/
namespace UFL.ControllerFields
open UFL.Controller UFL.RationalStorage UFL.RunHeights UFL.ScoreBits

class Layout (α : Type) where
  count : ℕ
  address : α ≃ Fin count

instance (n : ℕ) : Layout (Fin n) := ⟨n,Equiv.refl _⟩
instance [a : Layout α] [b : Layout β] : Layout (α ⊕ β) :=
  ⟨a.count+b.count,(Equiv.sumCongr a.address b.address).trans finSumFinEquiv⟩
instance [a : Layout α] [b : Layout β] : Layout (α × β) :=
  ⟨a.count*b.count,(Equiv.prodCongr a.address b.address).trans finProdFinEquiv⟩

abbrev Key (N J : ℕ) := Fin 4 ⊕ Fin N ⊕ (Fin J × Fin N) ⊕
  (Fin J × Fin N) ⊕ (Fin 3 × Fin J) ⊕ (Fin N × Fin N)

def slots (N J : ℕ) := 4+(N+(J*N+(J*N+(3*J+N*N))))

def address (N J : ℕ) : Key N J ≃ Fin (slots N J) := Layout.address

def field (p : Data N J) : Key N J → ℚ
  | .inl k => if k=0 then p.g else if k=1 then p.s else if k=2 then p.intercept else p.slope
  | .inr (.inl i) => p.fee i
  | .inr (.inr (.inl (j,i))) => p.d j i
  | .inr (.inr (.inr (.inl (j,i)))) => if i∈p.track j then 1 else 0
  | .inr (.inr (.inr (.inr (.inl (k,j))))) =>
    if k=0 then p.cap j else if k=1 then p.retain j else p.tail j
  | .inr (.inr (.inr (.inr (.inr (h,i))))) => p.q h i

theorem field_fits (p : Data N J) (u : ℕ) (hp : Bounded p u) (k : Key N J) :
    Fits (field p k) u := by
  rcases k with a|i|⟨j,i⟩|⟨j,i⟩|⟨k,j⟩|⟨h,i⟩
  · simp only [field]; split_ifs <;> first | exact hp.g | exact hp.s | exact hp.K | exact hp.B
  · exact hp.fee i
  · exact hp.d j i
  · simp only [field]; split_ifs <;> first | exact RatHeight.one_b _ | exact RatHeight.zero_b _
  · simp only [field]; split_ifs <;> first | exact hp.cap j | exact hp.retain j | exact hp.tail j
  · exact hp.q h i

def word (p : Data N J) (u : ℕ) (i : Fin (slots N J)) : WordStore.Word :=
  encodeField (u+1) (field p ((address N J).symm i))

theorem word_size (p : Data N J) (u : ℕ) (i : Fin (slots N J)) :
    (word p u i).length=2*(u+1)+1 := width _ _

theorem correct (p : Data N J) (u : ℕ) (hp : Bounded p u) (k : Key N J) :
    decodeField (u+1) (word p u (address N J k))=((field p k).num,(field p k).den) := by
  simp only [word,Equiv.symm_apply_apply]
  exact recover _ _ (RationalTreeCost.strict_fits (field_fits p u hp k))

#print axioms correct
end UFL.ControllerFields
