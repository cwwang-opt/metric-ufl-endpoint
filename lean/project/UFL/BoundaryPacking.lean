import UFL.ExecPacking
import UFL.BoundaryRepeated
import UFL.BoundaryGreedy

/-! Count radius-rank calls and original facility-identity comparisons in disjoint-ball packing. -/

namespace UFL.BoundaryPacking
open Finset UFL.BoundaryMeter UFL.BoundaryGreedy UFL.BoundaryRanks

variable {m n : ℕ}

def apart (A B : Finset (Fin m)) : Work Bool :=
  let left := items Fin.val Fin.val_injective A
  let right := items Fin.val Fin.val_injective B
  checkAll (fun i ↦ checkAll (call (fun j ↦ decide (i≠j))) right) left

theorem apart_eq (A B : Finset (Fin m)) : (apart A B).value=true ↔ Disjoint A B := by
  simp only [apart,all_value,items_mem,call,decide_eq_true_eq]
  rw [Finset.disjoint_left]
  constructor
  · intro h i ha hb; exact h i ha i hb rfl
  · intro h i ha j hb e; exact h ha (e.symm ▸ hb)

theorem apart_ticks (A B : Finset (Fin m)) : (apart A B).ticks ≤ m*m := by
  let left := items Fin.val Fin.val_injective A
  let right := items Fin.val Fin.val_injective B
  have h (i : Fin m) : (checkAll (call (fun j ↦ decide (i≠j))) right).ticks ≤ m := by
    have hh := all_ticks (call (fun j ↦ decide (i≠j))) right 1 (fun _ ↦ le_refl _)
    simpa only [right,items_length,Nat.mul_one] using hh.trans (by simpa [right,items_length] using B.card_le_univ)
  apply (all_ticks _ left m h).trans
  exact Nat.mul_le_mul_right _ (by simpa [left,items_length] using A.card_le_univ)

def survivors (B : Fin n → Finset (Fin m)) (a : Fin n) (U : Finset (Fin n)) : Work (Finset (Fin n)) :=
  let t := keep (fun j ↦ apart (B a) (B j)) (items Fin.val Fin.val_injective U)
  ⟨t.value.toFinset,t.ticks⟩

theorem survivors_eq (B : Fin n → Finset (Fin m)) (a : Fin n) (U : Finset (Fin n)) :
    (survivors B a U).value=U.filter (fun j ↦ Disjoint (B a) (B j)) := by
  ext j; simp [survivors,keep_mem,items_mem,apart_eq]

theorem survivors_ticks (B : Fin n → Finset (Fin m)) (a : Fin n) (U : Finset (Fin n)) :
    (survivors B a U).ticks ≤ n*(m*m) := by
  have ht := keep_ticks (fun j ↦ apart (B a) (B j)) (items Fin.val Fin.val_injective U) (m*m)
    (fun j ↦ apart_ticks _ _)
  apply ht.trans
  exact Nat.mul_le_mul_right _ (by simpa [items_length] using U.card_le_univ)

def pack (R : Fin n → ℚ) (B : Fin n → Finset (Fin m)) : ℕ → Finset (Fin n) → Work (Finset (Fin n))
  | 0,_ => ⟨∅,0⟩
  | k+1,U => if hu : U.Nonempty then
      let a := BoundaryRepeated.rankSearch R Fin.val Fin.val_injective U hu
      let t := survivors B a.value U
      let rest := pack R B k t.value
      ⟨insert a.value rest.value,a.ticks+t.ticks+rest.ticks⟩
    else ⟨∅,0⟩

theorem pack_value (R : Fin n → ℚ) (B : Fin n → Finset (Fin m)) (k : ℕ) (U : Finset (Fin n)) :
    (pack R B k U).value=ExecPacking.pack R B k U := by
  induction k generalizing U with
  | zero => rfl
  | succ k ih =>
    by_cases hu : U.Nonempty <;>
      simp only [pack,ExecPacking.pack,hu,↓reduceDIte,survivors_eq,BoundaryRepeated.search_eq,ih]

theorem pack_budget (R : Fin n → ℚ) (B : Fin n → Finset (Fin m)) (k : ℕ) (U : Finset (Fin n)) :
    (pack R B k U).ticks ≤ k*(n*(2*n+2)+n*(m*m)) := by
  induction k generalizing U with
  | zero => simp [pack]
  | succ k ih =>
    by_cases hu : U.Nonempty
    · let a := BoundaryRepeated.rankSearch R Fin.val Fin.val_injective U hu
      let t := survivors B a.value U
      have hc : U.card ≤ n := by simpa using U.card_le_univ
      have ha : a.ticks ≤ n*(2*n+2) := (BoundaryRepeated.search_ticks R Fin.val Fin.val_injective U hu).trans
        (Nat.mul_le_mul hc (by omega))
      have hsurv := survivors_ticks B a.value U
      have hrest := ih t.value
      simp only [pack,hu,↓reduceDIte]
      change a.ticks+t.ticks+(pack R B k t.value).ticks ≤ _
      change t.ticks ≤ _ at hsurv
      let b := n*(2*n+2)+n*(m*m)
      have ht : a.ticks+t.ticks+(pack R B k t.value).ticks ≤ b+k*b :=
        Nat.add_le_add (Nat.add_le_add ha hsurv) hrest
      exact ht.trans_eq ((Nat.add_comm _ _).trans (Nat.succ_mul k b).symm)
    · simp [pack,hu]

end UFL.BoundaryPacking
