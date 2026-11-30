import UFL.Grid
import UFL.BundleGrid

/-! # Preparing the finite rational LP comparator for single-pivot rounding -/

open Finset
open scoped BigOperators

namespace UFL.Prepare

variable {F J : Type} [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J]

/-- Finite grid data. All scores and the radii are rational, and the opening inequality is
    valid for arbitrary nonnegative heterogeneous prices chosen after preprocessing. -/
structure Data (Δ : ℕ) (u : ℚ) (y : F → ℚ) (x d : J → F → ℚ) where
  A : Finset (F × Fin Δ)
  S : J → Finset (F × Fin Δ)
  R : J → ℚ
  count : Δ ≤ A.card
  subset : ∀ j, S j ⊆ A
  sizes : ∀ j, (S j).card = Δ
  near : ∀ j i, i ∈ S j → d j i.1 ≤ R j
  radius_nonneg : ∀ j, 0 ≤ R j
  radius_sum : ∀ j, R j ≤ ∑ i ∈ S j, d j i.1
  opening : ∀ w : F → ℚ, (∀ i, 0 ≤ w i) →
    (∑ a ∈ A, (1/(Δ:ℚ))*w a.1) ≤ ((1+u)/(1-u)) * ∑ i, w i*y i
  connection : ∀ j, (∑ i ∈ S j, (1/(Δ:ℚ))*d j i.1) ≤ (∑ i, x j i*d j i)/(1-u)

omit [DecidableEq F] [Fintype J] [DecidableEq J] in
theorem Data.card_bound {Δ : ℕ} {u : ℚ} {y : F → ℚ} {x d : J → F → ℚ}
    (P : Data Δ u y x d) : P.A.card ≤ Fintype.card F * Δ := by
  simpa using P.A.card_le_univ

def trim (u τ : ℚ) (y : F → ℚ) (i : F) : ℚ :=
  if τ ≤ y i then UFL.Grid.inflated u (y i) else 0

def copies (Δ : ℕ) (u τ : ℚ) (y : F → ℚ) (i : F) : ℕ := ⌈trim u τ y i * Δ⌉₊

omit [Fintype F] [DecidableEq F] in
theorem slot_bounds (Δ : ℕ) (u τ : ℚ) (y : F → ℚ) (hΔ : 0 < Δ)
    (hu0 : 0 ≤ u) (hu : u < 1) (hτ : 0 ≤ τ) (hy : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1)
    (hgrid : 1/(Δ:ℚ) ≤ u*τ) (i : F) :
    copies Δ u τ y i ≤ Δ ∧
    trim u τ y i ≤ (copies Δ u τ y i:ℚ)*(1/(Δ:ℚ)) ∧
    (copies Δ u τ y i:ℚ)*(1/(Δ:ℚ)) ≤ ((1+u)/(1-u))*y i := by
  let v := trim u τ y i
  have hp : 0 < 1-u := sub_pos.mpr hu
  have hv0 : 0 ≤ v := by
    dsimp [v,trim,Grid.inflated]
    split
    · exact le_min zero_le_one (div_nonneg (hy i) hp.le)
    · rfl
  have hv1 : v ≤ 1 := by
    dsimp [v,trim,Grid.inflated]
    split
    · exact min_le_left _ _
    · norm_num
  have gpos : (0:ℚ) < Δ := by exact_mod_cast hΔ
  have hs := Grid.snapped_bounds Δ v hΔ hv0 hv1
  have hid : (copies Δ u τ y i:ℚ)*(1/(Δ:ℚ)) = Grid.snapped Δ v := by
    simp [copies, Grid.snapped,v, div_eq_mul_inv]
  constructor
  · change ⌈v*(Δ:ℚ)⌉₊ ≤ Δ
    exact Nat.ceil_le.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hv1 gpos.le])
  rw [hid]
  refine ⟨hs.1, ?_⟩
  by_cases hretain : τ ≤ y i
  · have hcost : v ≤ y i/(1-u) := by
      simpa only [v,trim,if_pos hretain,Grid.inflated] using min_le_right (1:ℚ) (y i/(1-u))
    have hprev : y i ≤ v := by
      simp only [v,trim,if_pos hretain,Grid.inflated]
      apply le_min (hy1 i)
      exact (le_div_iff₀ hp).mpr (by nlinarith [mul_nonneg (hy i) hu0])
    calc
      _ ≤ (1+u)*v := Grid.relative_snap Δ u τ v hΔ hu0 hτ (hretain.trans hprev) hv1 hgrid
      _ ≤ (1+u)*(y i/(1-u)) := mul_le_mul_of_nonneg_left hcost (by linarith)
      _ = _ := by ring
  · have hv : v = 0 := by simp [v,trim,hretain]
    simp only [hv,Grid.snapped,zero_mul,Nat.ceil_zero,Nat.cast_zero,zero_div]
    exact mul_nonneg (div_nonneg (by linarith) hp.le) (hy i)

/-- Every feasible collection of rational LP rows with a nonempty client set yields concrete
    active slots, nearest unit-mass rows, the true maximum radii, and both initial cost bounds. -/
theorem exists_data [Nonempty J] (Δ : ℕ) (u τ : ℚ) (y : F → ℚ) (x d : J → F → ℚ)
    (hΔ : 0 < Δ) (hu0 : 0 ≤ u) (hu : u < 1) (hτ : 0 ≤ τ) (hbudget : Fintype.card F * τ ≤ u)
    (hgrid : 1/(Δ:ℚ) ≤ u*τ) (hy : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1)
    (hx : ∀ j i, 0 ≤ x j i) (hxy : ∀ j i, x j i ≤ y i) (hd : ∀ j i, 0 ≤ d j i)
    (hone : ∀ j, ∑ i, x j i = 1) : Nonempty (Data Δ u y x d) := by
  classical
  let n := copies Δ u τ y
  let g : ℚ := 1/Δ
  have hΔ' : (0:ℚ) < Δ := by exact_mod_cast hΔ
  have hg : 0 < g := one_div_pos.mpr hΔ'
  have hunit : (Δ:ℚ)*g=1 := by dsimp [g]; field_simp [hΔ'.ne']
  have b := slot_bounds Δ u τ y hΔ hu0 hu hτ hy hy1 hgrid
  have hn (i : F) : n i ≤ Δ := (b i).1
  let A := BundleGrid.active n hn
  have rows (j : J) : ∃ S ⊆ A, S.card=Δ ∧
      (∑ a ∈ S, g*d j a.1) ≤ (∑ i, x j i * d j i)/(1-u) := by
    let a := Grid.retained τ (x j) y
    let r := ∑ i, a i
    have hr := Grid.normalized_row u τ (x j) y (d j) hu hτ hbudget
      (hx j) (hxy j) (hd j) (hone j)
    obtain ⟨hp,hs,hc,hcost⟩ := hr
    have hnorm (i : F) : 0 ≤ a i/r :=
      div_nonneg (Grid.retained_nonneg τ (x j) y (hx j) i) hp.le
    have hcap (i : F) : a i /r ≤ (n i:ℚ)*g := (hc i).trans (b i).2.1
    obtain ⟨S,hS,hsize,hh⟩ := BundleGrid.initial n hn g hg hunit (d j)
      (fun i ↦ a i/r) hnorm hcap hs
    exact ⟨S,hS,hsize,hh.trans (by simpa only [mul_comm] using hcost)⟩
  choose S subset size conn using rows
  have hnS (j : J) : (S j).Nonempty := card_pos.mp (by rw [size]; exact hΔ)
  let R := fun j ↦ (S j).sup' (hnS j) (fun i ↦ d j i.1)
  have radius (j : J) (i : F × Fin Δ) (hi : i ∈ S j) : d j i.1 ≤ R j :=
    Finset.le_sup' (fun a : F × Fin Δ ↦ d j a.1) hi
  let j0 := Classical.arbitrary J
  refine ⟨⟨A,S,R,?_,subset,size,radius,?_,?_,?_,conn⟩⟩
  · exact (size j0).symm.le.trans (card_le_card (subset j0))
  · intro j
    obtain ⟨i,hi⟩ := hnS j
    exact (hd j i.1).trans (radius j i hi)
  · intro j
    apply Finset.sup'_le (hnS j) _
    intro i hi
    exact single_le_sum (fun a _ ↦ hd j a.1) hi
  · intro w hw
    change (∑ a ∈ BundleGrid.active n hn, g*w a.1) ≤ _
    rw [BundleGrid.group_sum n hn (fun i ↦ g*w i),mul_sum]
    apply sum_le_sum
    intro i _
    have hi := mul_le_mul_of_nonneg_right (b i).2.2 (hw i)
    change (n i:ℚ)*(g*w i) ≤ ((1+u)/(1-u))*(w i*y i)
    calc
      _ = ((n i:ℚ)*g)*w i := by ring
      _ ≤ _ := hi
      _ = _ := by ring

end UFL.Prepare
