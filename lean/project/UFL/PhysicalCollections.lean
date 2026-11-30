import UFL.RunCache
import UFL.SlotKernels

/-! Realize the cache's customer-membership lookups and reset transitions on
    list representations with actual comparison counters. -/
namespace UFL.PhysicalCollections
open Finset UFL.Controller UFL.DeRand UFL.RationalRun UFL.RunCache UFL.SlotKernels

theorem slot_comparison (a b : Slot m Δ) :
    ((slotOrder m Δ).le a b ↔ (finProdFinEquiv a).val ≤ (finProdFinEquiv b).val) ∧
      (finProdFinEquiv a).val < m*Δ ∧ (finProdFinEquiv b).val < m*Δ :=
  ⟨Iff.rfl,(finProdFinEquiv a).isLt,(finProdFinEquiv b).isLt⟩

/-- The collection contains precisely the survivors and all reset slots at f. -/
def activeList (idx : Fin N → Slot m Δ) (v : DeRand.Vector N) (f : Fin m) : List (Slot m Δ) × ℕ :=
  let kept := ((List.finRange N).filter (fun i ↦ decide (v i=1))).map idx
  let replacement := (List.finRange Δ).map (fun i ↦ (f,i))
  unique (kept++replacement)

theorem active_list_spec (idx : Fin N → Slot m Δ) (v : DeRand.Vector N) (f : Fin m) :
    (activeList idx v f).1.toFinset=(univ.filter (fun i ↦ v i=1)).image idx ∪
      (univ : Finset (Fin Δ)).image (fun i ↦ (f,i)) ∧ (activeList idx v f).2≤(N+Δ)^2 := by
  let kept := ((List.finRange N).filter (fun i ↦ decide (v i=1))).map idx
  let replacement := (List.finRange Δ).map (fun i ↦ (f,i))
  have h := unique_spec (kept++replacement)
  have hl : kept.length ≤ N := by
    simpa [kept] using (List.length_filter_le (fun i ↦ decide (v i=1)) (List.finRange N))
  constructor
  · change (unique (kept++replacement)).1.toFinset = _
    rw [h.1]; ext a; simp [kept,replacement]
  · apply h.2.2.2.trans
    have hs : (kept++replacement).length ≤ N+Δ := by simpa [replacement] using Nat.add_le_add_right hl Δ
    gcongr

def retainedList (p : Data N J) (idx : Fin N → Slot m Δ) (z : Option (Fin N)) (v : DeRand.Vector N)
    (j : Fin J) : List (Slot m Δ) × ℕ :=
  unique (((List.finRange N).filter (fun i ↦ decide (p.keep z j i=true ∧ v i=1))).map idx)

theorem retained_spec (p : Data N J) (idx : Fin N → Slot m Δ) (z : Option (Fin N))
    (v : DeRand.Vector N) (j : Fin J) :
    (retainedList p idx z v j).1.toFinset=(univ.filter (fun i ↦ p.keep z j i=true ∧ v i=1)).image idx ∧
      (retainedList p idx z v j).2≤N^2 := by
  let xs := (List.finRange N).filter (fun i ↦ decide (p.keep z j i=true ∧ v i=1))
  have h := unique_spec (xs.map idx)
  have hs : xs.length ≤ N := by
    simpa [xs] using (List.length_filter_le (fun i ↦ decide (p.keep z j i=true ∧ v i=1)) (List.finRange N))
  constructor
  · change (unique (xs.map idx)).1.toFinset = _
    rw [h.1]; ext k; simp [xs]
  · apply h.2.2.2.trans; simp only [List.length_map]; gcongr

theorem track_cell (t : State m J Δ) (old : Fin J → List (Slot m Δ))
    (hr : ∀ j, ((old j):Multiset (Slot m Δ))=(t.tracked j).val) (j : Fin J) (i : Fin t.active.card) :
    (probe (sortedIndex t i).val (old j)).1=decide ((sortedIndex t i).val ∈ t.tracked j) ∧
    (probe (sortedIndex t i).val (old j)).2 ≤ m*Δ := by
  have h := probe_spec (sortedIndex t i).val (old j)
  have hs : (old j).length=(t.tracked j).card := by simpa using congrArg Multiset.card (hr j)
  have he : (sortedIndex t i).val ∈ old j ↔ (sortedIndex t i).val ∈ t.tracked j := by
    change (sortedIndex t i).val ∈ ((old j):Multiset (Slot m Δ)) ↔ _
    rw [hr j]; rfl
  exact ⟨by rw [h.1]; simp only [he],h.2.trans (hs.le.trans (UFL.RunCounts.tracked_cap t j))⟩

theorem track_table_cost (t : State m J Δ) (old : Fin J → List (Slot m Δ))
    (hr : ∀ j, ((old j):Multiset (Slot m Δ))=(t.tracked j).val) :
    (∑ j : Fin J, ∑ i : Fin t.active.card, (probe (sortedIndex t i).val (old j)).2) ≤
      J*(t.active.card*(m*Δ)) := by
  calc
    _ ≤ ∑ _ : Fin J, ∑ _ : Fin t.active.card, m*Δ := Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun i _ ↦ (track_cell t old hr j i).2
    _ = _ := by simp

end UFL.PhysicalCollections
