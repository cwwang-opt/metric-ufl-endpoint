import UFL.BoundaryMeter

/-! Explicit rank comparisons for nearest-copy selection. Sorting enumerates a finite set
    using only its integer identity. The counter covers calls to the rational score rank. -/

namespace UFL.BoundaryRanks
open Finset UFL.BoundaryMeter

variable {I K : Type*} [LinearOrder K]

def least (rank : I → K) (a : I) : List I → Work I
  | [] => ⟨a,0⟩
  | x::xs =>
      let new := call rank x
      let old := call rank a
      let best := if new.value < old.value then x else a
      let tail := least rank best xs
      ⟨tail.value,new.ticks+old.ticks+tail.ticks⟩

theorem least_ticks (rank : I → K) (xs : List I) (a : I) : (least rank a xs).ticks=2*xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [least,call,ih,List.length_cons]; omega

theorem least_spec (rank : I → K) (xs : List I) (a : I) :
    let r := (least rank a xs).value
    (r=a ∨ r∈xs) ∧ rank r ≤ rank a ∧ ∀ x ∈ xs,rank r ≤ rank x := by
  induction xs generalizing a with
  | nil => simp [least]
  | cons x xs ih =>
    let b := if rank x < rank a then x else a
    have hab : rank b ≤ rank a ∧ rank b ≤ rank x ∧ (b=a ∨ b=x) := by
      by_cases h : rank x < rank a
      · simp [b,h,h.le]
      · simp [b,h,le_of_not_gt h]
    let r := (least rank b xs).value
    have ht := ih b
    change (r=b ∨ r∈xs) ∧ rank r ≤ rank b ∧ ∀ i∈xs,rank r ≤ rank i at ht
    change (r=a ∨ r∈x::xs) ∧ rank r ≤ rank a ∧ ∀ i∈x::xs,rank r ≤ rank i
    refine ⟨?_,ht.2.1.trans hab.1,?_⟩
    · rcases ht.1 with he | hm
      · rcases hab.2.2 with hb | hb
        · exact Or.inl (he.trans hb)
        · exact Or.inr (List.mem_cons.mpr (Or.inl (he.trans hb)))
      · exact Or.inr (List.mem_cons_of_mem _ hm)
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hm
      · exact ht.2.1.trans hab.2.1
      · exact ht.2.2 i hm

def items (index : I → ℕ) (hi : Function.Injective index) (B : Finset I) : List I :=
  letI : LinearOrder I := LinearOrder.lift' index hi
  B.sort (· ≤ ·)

theorem items_length (index : I → ℕ) (hi : Function.Injective index) (B : Finset I) :
    (items index hi B).length=B.card := by simp [items]

theorem items_mem (index : I → ℕ) (hi : Function.Injective index) (B : Finset I) (i : I) :
    i∈items index hi B ↔ i∈B := by simp [items]

theorem items_ne (index : I → ℕ) (hi : Function.Injective index) (B : Finset I) (h : B.Nonempty) :
    items index hi B ≠ [] := by
  intro he
  have hl := items_length index hi B
  rw [he] at hl
  have hp := card_pos.mpr h
  simp only [List.length_nil] at hl
  omega

def choose (cost : I → ℚ) (index : I → ℕ) (hi : Function.Injective index) (B : Finset I)
    (h : B.Nonempty) : Work I :=
  let xs := items index hi B
  least (ExecSelect.key cost index) (xs.head (items_ne index hi B h)) xs

theorem choose_ticks (cost : I → ℚ) (index : I → ℕ) (hi : Function.Injective index) (B : Finset I)
    (h : B.Nonempty) : (choose cost index hi B h).ticks=2*B.card := by
  simp only [choose,least_ticks,items_length]

theorem choose_eq [DecidableEq I] (cost : I → ℚ) (index : I → ℕ) (hi : Function.Injective index)
    (B : Finset I) (h : B.Nonempty) : (choose cost index hi B h).value=ExecSelect.argmin cost index hi B h := by
  let rank := ExecSelect.key cost index
  let xs := items index hi B
  let a := xs.head (items_ne index hi B h)
  let b := (least rank a xs).value
  let z := ExecSelect.argmin cost index hi B h
  have hb := least_spec rank xs a
  change (b=a ∨ b∈xs) ∧ rank b ≤ rank a ∧ ∀ i∈xs,rank b ≤ rank i at hb
  have hmem : b∈B := by
    apply (items_mem index hi B b).mp
    rcases hb.1 with he | hm
    · rw [he]; exact List.head_mem _
    · exact hm
  have hz := ExecSelect.select_spec B h rank (ExecSelect.key_injective cost index hi)
  change z∈B ∧ ∀ i∈B,rank z ≤ rank i at hz
  change b=z
  exact ExecSelect.key_injective cost index hi (le_antisymm
    (hb.2.2 z ((items_mem index hi B z).mpr hz.1)) (hz.2 b hmem))

theorem firstK_profile [DecidableEq I] (cost : I → ℚ) (index : I → ℕ) (hi : Function.Injective index)
    (k : ℕ) (B : Finset I) :
    (prefixRun (choose cost index hi) k B).value=ExecSelect.firstK cost index hi k B ∧
    (prefixRun (choose cost index hi) k B).ticks ≤ k*(2*B.card) := by
  refine ⟨prefix_value cost index hi _ (choose_eq cost index hi) k B,prefix_budget _ k _ B ?_⟩
  intro S hS h
  rw [choose_ticks]
  exact Nat.mul_le_mul_left _ (card_le_card hS)

#print axioms UFL.BoundaryRanks.firstK_profile

end UFL.BoundaryRanks
