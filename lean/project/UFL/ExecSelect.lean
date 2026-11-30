import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Init
import Mathlib.Tactic

/-! Executable least rational score, with a specified injective integer tie index. -/

open Finset

namespace UFL.ExecSelect

variable {I K : Type*} [DecidableEq I] [LinearOrder K]

private theorem unique_min (A : Finset I) (hA : A.Nonempty) (rank : I → K)
    (inj : Function.Injective rank) : ∃! i, i ∈ A ∧ rank i = A.inf' hA rank := by
  obtain ⟨i,hi,hmin⟩ := A.exists_min_image rank hA
  have he : rank i = A.inf' hA rank := le_antisymm (le_inf' hA _ hmin) (inf'_le _ hi)
  exact ⟨i,⟨hi,he⟩,fun j hj ↦ inj (hj.2.trans he.symm)⟩

def select (A : Finset I) (hA : A.Nonempty) (rank : I → K) (inj : Function.Injective rank) : I :=
  A.choose (fun i ↦ rank i = A.inf' hA rank) (unique_min A hA rank inj)

theorem select_spec (A : Finset I) (hA : A.Nonempty) (rank : I → K) (inj : Function.Injective rank) :
    select A hA rank inj ∈ A ∧ ∀ j ∈ A, rank (select A hA rank inj) ≤ rank j := by
  have h := Finset.choose_spec (fun i ↦ rank i = A.inf' hA rank) A (unique_min A hA rank inj)
  exact ⟨h.1,fun j hj ↦ h.2.le.trans (inf'_le rank hj)⟩

def key (score : I → ℚ) (index : I → ℕ) (i : I) : ℚ ×ₗ ℕ := toLex (score i,index i)

theorem key_injective (score : I → ℚ) (index : I → ℕ) (hi : Function.Injective index) :
    Function.Injective (key score index) := by
  intro a b hab
  exact hi (congrArg (fun k : ℚ ×ₗ ℕ ↦ (ofLex k).2) hab)

def argmin (score : I → ℚ) (index : I → ℕ) (hi : Function.Injective index)
    (A : Finset I) (hA : A.Nonempty) : I :=
  select A hA (key score index) (key_injective score index hi)

theorem argmin_spec (score : I → ℚ) (index : I → ℕ) (hi : Function.Injective index)
    (A : Finset I) (hA : A.Nonempty) :
    argmin score index hi A hA ∈ A ∧ ∀ j ∈ A, score (argmin score index hi A hA) ≤ score j := by
  obtain ⟨hmem,hmin⟩ := select_spec A hA (key score index) (key_injective score index hi)
  exact ⟨hmem,fun j hj ↦ Prod.Lex.monotone_fst _ _ (hmin j hj)⟩

def firstK (score : I → ℚ) (index : I → ℕ) (hi : Function.Injective index) : ℕ → Finset I → Finset I
  | 0, _ => ∅
  | k+1, A => if hA : A.Nonempty then
      let a := argmin score index hi A hA
      insert a (firstK score index hi k (A.erase a))
    else ∅

theorem prefix_spec (score : I → ℚ) (index : I → ℕ) (hinj : Function.Injective index)
    (k : ℕ) (A : Finset I) (hk : k ≤ A.card) :
    let S := firstK score index hinj k A
    S ⊆ A ∧ S.card=k ∧ ∀ i ∈ S, ∀ t ∈ A, t ∉ S → score i ≤ score t := by
  induction k generalizing A with
  | zero => exact ⟨empty_subset _,card_empty,by simp [firstK]⟩
  | succ k ih =>
    have hA : A.Nonempty := card_pos.mp (by omega)
    let a := argmin score index hinj A hA
    obtain ⟨ha,hmin⟩ := argmin_spec score index hinj A hA
    change a ∈ A at ha
    let U := firstK score index hinj k (A.erase a)
    obtain ⟨hU,hcard,ho⟩ := ih (A.erase a) (by rw [card_erase_of_mem ha]; omega)
    have haU : a ∉ U := fun h ↦ notMem_erase _ _ (hU h)
    rw [firstK,dif_pos hA]
    refine ⟨insert_subset ha (hU.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem haU,hcard]
    · intro i hi t ht htn
      obtain ⟨hta,htU⟩ := not_or.mp (fun e ↦ htn (mem_insert.mpr e))
      rcases mem_insert.mp hi with rfl | hi
      · exact hmin _ ht
      · exact ho i hi t (mem_erase.mpr ⟨hta,ht⟩) htU

end UFL.ExecSelect
