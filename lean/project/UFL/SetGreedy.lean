import UFL.PhysicalAugment
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold

/-! # The actual finite-set greedy algorithm

The seed includes all free sites. Zero-fee sites then have zero residual gain. Each improving
step adds an actual previously unopened site, and each stopped step literally repeats its state.
The cardinality argument gives a stop by step m on an arbitrary finite input. -/

open Finset
open scoped BigOperators

namespace UFL.SetGreedy
noncomputable section

structure State (m : ℕ) where
  sites : Finset (Fin m)
  nonempty : sites.Nonempty

variable {m n : ℕ} (d : Fin n → Fin m → ℝ) (fee : Fin m → ℝ)

def near (s : State m) (j : Fin n) : ℝ := s.sites.inf' s.nonempty (d j)

def openedCost (s : State m) : ℝ := ∑ i ∈ s.sites, fee i

/-- Preopen all free facilities before evaluating any ratio. -/
def addFree (s : State m) : State m := by
  classical
  exact ⟨s.sites ∪ univ.filter (fun i ↦ fee i = 0), s.nonempty.mono subset_union_left⟩

theorem free_mem (s : State m) (i : Fin m) (hf : fee i = 0) :
    i ∈ (addFree fee s).sites := by
  classical
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hf⟩)

theorem free_cost (s : State m) : openedCost fee (addFree fee s) = openedCost fee s := by
  classical
  symm
  apply sum_subset (show s.sites ⊆ (addFree fee s).sites from subset_union_left)
  intro i hi hnot
  exact (mem_filter.mp ((mem_union.mp hi).resolve_left hnot)).2

theorem free_nearer (s : State m) (j : Fin n) : near d (addFree fee s) j ≤ near d s j := by
  apply Finset.le_inf' s.nonempty (d j)
  intro i hi
  exact Finset.inf'_le (d j) (mem_union_left _ hi)

/-- A scaled weak seed inequality survives free-site preprocessing with the same right-hand side. -/
theorem free_seed_bound (s : State m) (delta B : ℝ)
    (h : delta*openedCost fee s + (∑ j, near d s j) ≤ B) :
    delta*openedCost fee (addFree fee s) + (∑ j, near d (addFree fee s) j) ≤ B := by
  rw [free_cost]
  exact (add_le_add (le_refl _) (sum_le_sum (fun j _ ↦ free_nearer d fee s j))).trans h

def gain (s : State m) (i : Fin m) : ℝ := ∑ j, max (near d s j - d j i) 0

def ratio (s : State m) (i : Fin m) : ℝ := gain d s i / fee i

private theorem best_exists (s : State m) :
    ∃ i : Fin m, ∀ b, ratio d fee s b ≤ ratio d fee s i := by
  have hu : (univ : Finset (Fin m)).Nonempty := s.nonempty.mono (subset_univ _)
  obtain ⟨i, _, h⟩ := exists_max_image univ (ratio d fee s) hu
  exact ⟨i, fun b ↦ h b (mem_univ _)⟩

private def maximizers (s : State m) : Finset (Fin m) := by
  classical
  exact univ.filter (fun i ↦ ∀ b, ratio d fee s b ≤ ratio d fee s i)

private theorem maximizers_ne (s : State m) : (maximizers d fee s).Nonempty := by
  classical
  obtain ⟨i, hi⟩ := best_exists d fee s
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

/-- A fixed global tie rule: the least original index among all gain maximizers. -/
def best (s : State m) : Fin m := (maximizers d fee s).min' (maximizers_ne d fee s)

theorem best_ge (s : State m) (i : Fin m) :
    ratio d fee s i ≤ ratio d fee s (best d fee s) := by
  classical
  have hm : best d fee s ∈ maximizers d fee s :=
    min'_mem (maximizers d fee s) (maximizers_ne d fee s)
  exact (mem_filter.mp hm).2 i

def level (s : State m) : ℝ := max 1 (ratio d fee s (best d fee s))

def advance (s : State m) : State m :=
  if 1 < ratio d fee s (best d fee s) then
    ⟨insert (best d fee s) s.sites, insert_nonempty _ _⟩
  else s

private theorem opened_gain (s : State m) (i : Fin m) (hi : i ∈ s.sites) :
    gain d s i = 0 := by
  apply sum_eq_zero
  intro j _
  exact max_eq_right (sub_nonpos.mpr (Finset.inf'_le (d j) hi))

private theorem improving_new (s : State m) (i : Fin m) (h : 1 < ratio d fee s i) :
    i ∉ s.sites := by
  intro hi
  norm_num [ratio, opened_gain d s i hi] at h

private theorem improving_fee (s : State m) (i : Fin m) (hfee : ∀ i, 0 ≤ fee i)
    (h : 1 < ratio d fee s i) : 0 < fee i := by
  by_contra! hnon
  have hz := le_antisymm hnon (hfee i)
  norm_num [ratio, hz] at h

/-- The chosen level bounds each actual facility's positive-part saving. -/
theorem all_caps (s : State m) (hfee : ∀ i, 0 ≤ fee i)
    (hfree : ∀ i, fee i = 0 → i ∈ s.sites) (i : Fin m) :
    gain d s i ≤ level d fee s * fee i := by
  by_cases hz : fee i = 0
  · simp [hz, opened_gain d s i (hfree i hz)]
  · have hp := lt_of_le_of_ne (hfee i) (Ne.symm hz)
    exact (div_le_iff₀ hp).1 ((best_ge d fee s i).trans (le_max_right _ _))

private theorem physical (s : State m) (hfee : ∀ i, 0 ≤ fee i) :
    Augment.PhysicalStep d fee (near d s) (near d (advance d fee s))
      (openedCost fee s) (openedCost fee (advance d fee s)) (level d fee s) := by
  let i := best d fee s
  by_cases h : 1 < ratio d fee s i
  · have hn := improving_new d fee s i h
    have hp := improving_fee d fee s i hfee h
    have hopen : advance d fee s = ⟨insert i s.sites, insert_nonempty _ _⟩ := ite_eq_left h
    have hlevel : level d fee s = gain d s i/fee i := max_eq_right h.le
    left
    refine ⟨i, hp, ?_, ?_, ?_⟩
    · simp [hopen, openedCost, sum_insert hn, add_comm]
    · intro j
      rw [hopen]
      change (insert i s.sites).inf' _ (d j) = min (s.sites.inf' s.nonempty (d j)) (d j i)
      exact (Finset.inf'_insert (b := i) s.nonempty (d j)).trans (min_comm _ _)
    · rw [hlevel]
      change gain d s i = gain d s i / fee i * fee i
      field_simp
  · have hsame : advance d fee s = s := ite_eq_right h
    exact Or.inr ⟨max_eq_left (le_of_not_gt h), by rw [hsame], fun _ ↦ by rw [hsame]⟩

def orbit (seed : State m) : ℕ → State m
  | 0 => seed
  | k+1 => advance d fee (orbit seed k)

private theorem sites_grow (s : State m) : s.sites ⊆ (advance d fee s).sites := by
  unfold advance
  split
  · exact subset_insert _ _
  · exact Subset.rfl

private theorem seed_le (seed : State m) (k : ℕ) : seed.sites ⊆ (orbit d fee seed k).sites := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact ih.trans (sites_grow d fee _)

/-- An improving orbit either has already stopped or has added at least one site at each
    previous step. Once the conditional selects the unchanged state it stays unchanged. -/
private theorem stop_or_card (seed : State m) (k : ℕ) :
    level d fee (orbit d fee seed k) = 1 ∨ k ≤ (orbit d fee seed k).sites.card := by
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
    let s := orbit d fee seed k
    change level d fee (advance d fee s) = 1 ∨ _ ≤ (advance d fee s).sites.card
    by_cases h : 1 < ratio d fee s (best d fee s)
    · have hlev : 1 < level d fee s := lt_of_lt_of_le h (le_max_right _ _)
      have hk : k ≤ s.sites.card := ih.resolve_left (ne_of_gt hlev)
      have hn := improving_new d fee s _ h
      right
      simp [advance, h, hn]
      omega
    · have hs : advance d fee s = s := ite_eq_right h
      exact Or.inl (by rw [hs]; exact max_eq_left (le_of_not_gt h))

theorem stop_at_m (seed : State m) : level d fee (orbit d fee seed m) = 1 := by
  let s := orbit d fee seed m
  change level d fee s = 1
  rcases stop_or_card d fee seed m with h | h
  · exact h
  · have hu : s.sites = univ := s.sites.card_eq_iff_eq_univ.mp
      (le_antisymm s.sites.card_le_univ (by simpa using h))
    have hi : best d fee s ∈ s.sites := by rw [hu]; exact mem_univ _
    simp [level, ratio, opened_gain d s _ hi]

/-- Endpoint for the concrete greedy algorithm, conditional only on the weak scaled seed,
    a feasible nonnegative LP comparator, and the stated rational-scale interval. -/
theorem endpoint (seed : State m) (hfee : ∀ i, 0 ≤ fee i)
    (hfree : ∀ i, fee i = 0 → i ∈ seed.sites)
    (delta z : ℝ) (hd : 1 ≤ delta) (y : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (cost distStar : ℝ) (hcost : cost = ∑ i, fee i * y i)
    (hdistStar : distStar = ∑ j, ∑ i, x j i * d j i)
    (hf : 0 ≤ cost) (hc : 0 ≤ distStar)
    (hx : ∀ j i, 0 ≤ x j i) (hxy : ∀ j i, x j i ≤ y i)
    (hy : ∀ i, 0 ≤ y i) (hrow : ∀ j, ∑ i, x j i = 1)
    (hbase : delta*openedCost fee seed + (∑ j, near d seed j) ≤
      (1+(1/1000)/((m+1:ℕ):ℝ)) * (delta*cost) +
      ((1+2/Real.exp 1)+(1/1000)/((m+1:ℕ):ℝ))*distStar)
    (hroot : 1+z = 1+2*Real.exp (-(1+z)))
    (hlo : z+(3/100)/((m+1:ℕ):ℝ) ≤ Real.log delta)
    (hhi : Real.log delta ≤ z+(4/100)/((m+1:ℕ):ℝ)) :
    openedCost fee (orbit d fee seed (m+1)) + (∑ j, near d (orbit d fee seed (m+1)) j) ≤
      (1+z-(1/200)/((m+1:ℕ):ℝ))*(cost+distStar) := by
  apply Augment.physical_endpoint delta z hd d fee y x cost distStar hcost hdistStar
    hf hc hx hxy hy hrow (fun k ↦ near d (orbit d fee seed k))
    (fun k ↦ openedCost fee (orbit d fee seed k)) (fun k ↦ level d fee (orbit d fee seed k))
    (fun _ ↦ le_max_left _ _) (stop_at_m d fee seed)
    (fun k ↦ physical d fee (orbit d fee seed k) hfee) _ hbase hroot hlo hhi
  intro k i
  exact all_caps d fee _ hfee (fun j hz ↦ seed_le d fee seed k (hfree j hz)) i

/-- Version for an arbitrary nonempty weak seed. All free sites are inserted by the algorithm. -/
theorem endpoint_from_seed (seed : State m) (hfee : ∀ i, 0 ≤ fee i)
    (delta z : ℝ) (hd : 1 ≤ delta) (y : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (cost distStar : ℝ) (hcost : cost = ∑ i, fee i * y i)
    (hdistStar : distStar = ∑ j, ∑ i, x j i * d j i)
    (hf : 0 ≤ cost) (hc : 0 ≤ distStar)
    (hx : ∀ j i, 0 ≤ x j i) (hxy : ∀ j i, x j i ≤ y i)
    (hy : ∀ i, 0 ≤ y i) (hrow : ∀ j, ∑ i, x j i = 1)
    (hbase : delta*openedCost fee seed + (∑ j, near d seed j) ≤
      (1+(1/1000)/((m+1:ℕ):ℝ)) * (delta*cost) +
      ((1+2/Real.exp 1)+(1/1000)/((m+1:ℕ):ℝ))*distStar)
    (hroot : 1+z = 1+2*Real.exp (-(1+z)))
    (hlo : z+(3/100)/((m+1:ℕ):ℝ) ≤ Real.log delta)
    (hhi : Real.log delta ≤ z+(4/100)/((m+1:ℕ):ℝ)) :
    let answer := orbit d fee (addFree fee seed) (m+1)
    openedCost fee answer + (∑ j, near d answer j) ≤
      (1+z-(1/200)/((m+1:ℕ):ℝ))*(cost+distStar) :=
  endpoint d fee (addFree fee seed) hfee (free_mem fee seed) delta z hd y x cost distStar
    hcost hdistStar hf hc hx hxy hy hrow (free_seed_bound d fee seed delta _ hbase) hroot hlo hhi

end
end UFL.SetGreedy
