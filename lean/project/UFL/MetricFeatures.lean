import Mathlib

/-! # A rational facility metric from the connection table alone

The customer distance coordinates preserve every customer-to-facility distance.
Their sup metric on facility columns is rational and computable. The empty
customer type is permitted by adding zero to the finite maximum. -/

namespace UFL.MetricFeatures

open Finset

variable {I J X : Type*} [Fintype J] [PseudoMetricSpace X]

def pairValues (d : J → I → ℚ) (a b : I) : Finset ℚ :=
  insert 0 (univ.image (fun j => |d j a - d j b|))

def pairDistance (d : J → I → ℚ) (a b : I) : ℚ :=
  (pairValues d a b).max' ⟨0, Finset.mem_insert_self _ _⟩

noncomputable def customerCoordinates (cli : J → X) (x : X) : J → ℝ :=
  fun k => dist x (cli k)

noncomputable def facilityCoordinates (d : J → I → ℚ) (i : I) : J → ℝ :=
  fun k => (d k i : ℝ)

theorem pairDistance_eq (d : J → I → ℚ) (a b : I) :
    dist (facilityCoordinates d a) (facilityCoordinates d b) = (pairDistance d a b : ℝ) := by
  have h0 : (0:ℚ) ≤ pairDistance d a b :=
    Finset.le_max' _ _ (mem_insert_self _ _)
  apply le_antisymm
  · apply (dist_pi_le_iff (show 0 ≤ (pairDistance d a b : ℝ) by exact_mod_cast h0)).2
    intro k
    have hk : |d k a - d k b| ∈ pairValues d a b :=
      mem_insert_of_mem (mem_image_of_mem _ (mem_univ k))
    have hka : |d k a - d k b| ≤ pairDistance d a b := Finset.le_max' _ _ hk
    rw [Real.dist_eq]
    change |(d k a:ℝ) - (d k b:ℝ)| ≤ _
    exact_mod_cast hka
  · have hv : pairDistance d a b ∈ pairValues d a b := Finset.max'_mem _ _
    rcases mem_insert.mp hv with hzero | him
    · rw [hzero]
      exact_mod_cast (dist_nonneg : 0 ≤ dist (facilityCoordinates d a) (facilityCoordinates d b))
    · obtain ⟨k,_,hk⟩ := mem_image.mp him
      rw [← hk, Rat.cast_abs, Rat.cast_sub]
      exact dist_le_pi_dist (facilityCoordinates d a) (facilityCoordinates d b) k

theorem customer_isometric (cli : J → X) (j : J) (x : X) :
    dist (customerCoordinates cli (cli j)) (customerCoordinates cli x) = dist (cli j) x := by
  apply le_antisymm
  · apply (dist_pi_le_iff dist_nonneg).2
    intro k
    exact abs_dist_sub_le (cli j) x (cli k)
  · have hk := dist_le_pi_dist (customerCoordinates cli (cli j)) (customerCoordinates cli x) j
    simpa [customerCoordinates, Real.dist_eq, dist_comm x (cli j)] using hk

theorem connection_table (cli : J → X) (loc : I → X) (d : J → I → ℚ)
    (hmetric : ∀ j i, dist (cli j) (loc i) = (d j i : ℝ)) (j : J) (i : I) :
    dist (customerCoordinates cli (cli j)) (facilityCoordinates d i) = (d j i : ℝ) := by
  have hf : facilityCoordinates d i = customerCoordinates cli (loc i) := by
    funext k
    exact (hmetric k i).symm.trans (dist_comm _ _)
  rw [hf, customer_isometric, hmetric]

section
variable [Fintype I]

/-- A customer's coordinates can also be computed from the table alone,
using the same maximum on its rows. -/
def customerValue (d : J → I → ℚ) (j k : J) : ℚ :=
  pairDistance (fun i t => d t i) j k

noncomputable def rationalCustomer (d : J → I → ℚ) (j : J) : J → ℝ :=
  fun k => (customerValue d j k : ℝ)

theorem customerValue_le (cli : J → X) (loc : I → X) (d : J → I → ℚ)
    (hm : ∀ j i, dist (cli j) (loc i) = (d j i : ℝ)) (j k : J) :
    (customerValue d j k : ℝ) ≤ dist (cli j) (cli k) := by
  rw [customerValue, ← pairDistance_eq]
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  rw [Real.dist_eq]
  change |(d j i : ℝ) - (d k i : ℝ)| ≤ _
  rw [← hm, ← hm]
  exact abs_dist_sub_le (cli j) (cli k) (loc i)

/-- All customer and facility coordinates can be chosen rational, without
knowing any customer-to-customer or facility-to-facility distances. -/
theorem rational_connection_table (cli : J → X) (loc : I → X) (d : J → I → ℚ)
    (hm : ∀ j i, dist (cli j) (loc i) = (d j i : ℝ)) (j : J) (i : I) :
    dist (rationalCustomer d j) (facilityCoordinates d i) = (d j i : ℝ) := by
  have hd : 0 ≤ (d j i : ℝ) := (hm j i) ▸ dist_nonneg
  apply le_antisymm
  · apply (dist_pi_le_iff hd).2
    intro k
    have hu := (customerValue_le cli loc d hm j k).trans (dist_triangle (cli j) (loc i) (cli k))
    rw [hm, dist_comm (loc i) (cli k), hm] at hu
    have hl : |(d j i : ℝ) - (d k i : ℝ)| ≤ (customerValue d j k : ℝ) := by
      rw [customerValue, ← pairDistance_eq]
      exact dist_le_pi_dist (facilityCoordinates (fun i t => d t i) j)
        (facilityCoordinates (fun i t => d t i) k) i
    change |(customerValue d j k : ℝ) - (d k i : ℝ)| ≤ _
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hl).1], by linarith only [hu]⟩
  · have hz : (customerValue d j j : ℝ) = 0 := by
      rw [customerValue, ← pairDistance_eq, dist_self]
    have hk := dist_le_pi_dist (rationalCustomer d j) (facilityCoordinates d i) j
    change |(customerValue d j j : ℝ) - (d j i : ℝ)| ≤ _ at hk
    simpa only [hz, zero_sub, abs_neg, abs_of_nonneg hd] using hk

end

end UFL.MetricFeatures
