import UFL.MetricFeatures
import UFL.LPInterface
import UFL.LPEncoding

namespace UFL.RationalProblem
open Finset UFL.MetricFeatures UFL.LPMatrix UFL.LPInterface
variable {m n : ℕ}

/-- Binary rational input with a finite, directly checkable metric promise. -/
structure Instance (m n : ℕ) where
  fee : Fin m → ℚ
  d : Fin n → Fin m → ℚ
  fee0 : ∀ i, 0 ≤ fee i
  d0 : ∀ j i, 0 ≤ d j i
  triangle : ∀ j k i h, d j i ≤ d j h + d k h + d k i

theorem induced_triangle {X : Type*} [PseudoMetricSpace X]
    (cli : Fin n → X) (loc : Fin m → X) (d : Fin n → Fin m → ℚ)
    (hd : ∀ j i, dist (cli j) (loc i)=(d j i:ℝ)) (j k i h) :
    d j i ≤ d j h + d k h + d k i := by
  have hh := (dist_triangle (cli j) (loc h) (loc i)).trans
    (add_le_add (le_refl _) (dist_triangle (loc h) (cli k) (loc i)))
  rw [dist_comm (loc h) (cli k)] at hh
  simp only [hd] at hh
  exact_mod_cast (by linarith only [hh] : (d j i:ℝ) ≤ (d j h:ℝ)+(d k h:ℝ)+(d k i:ℝ))

theorem coords (p : Instance m n) (j : Fin n) (i : Fin m) :
    dist (rationalCustomer p.d j) (facilityCoordinates p.d i) = (p.d j i:ℝ) := by
  have h0 : 0 ≤ (p.d j i:ℝ) := by exact_mod_cast p.d0 j i
  apply le_antisymm
  · apply (dist_pi_le_iff h0).2
    intro k
    have hu : customerValue p.d j k ≤ p.d j i+p.d k i := by
      have hmem : customerValue p.d j k ∈ pairValues (fun i t => p.d t i) j k :=
        Finset.max'_mem (pairValues (fun i t => p.d t i) j k) ⟨0,Finset.mem_insert_self _ _⟩
      rcases mem_insert.mp hmem with hzero | ha
      · rw [hzero]; exact add_nonneg (p.d0 _ _) (p.d0 _ _)
      · obtain ⟨h,_,he⟩ := mem_image.mp ha
        rw [← he]
        exact abs_le.mpr ⟨by linarith only [p.triangle k j h i],by linarith only [p.triangle j k h i]⟩
    have hl : |p.d j i-p.d k i| ≤ customerValue p.d j k := by
      unfold customerValue pairDistance
      apply Finset.le_max'
      exact mem_insert_of_mem (mem_image_of_mem (fun h => |p.d j h-p.d k h|) (mem_univ i))
    change |(customerValue p.d j k:ℝ)-(p.d k i:ℝ)| ≤ (p.d j i:ℝ)
    exact_mod_cast (abs_le.mpr ⟨by linarith only [(abs_le.mp hl).1],by linarith only [hu]⟩ :
      |customerValue p.d j k-p.d k i| ≤ p.d j i)
  · have hh := dist_le_pi_dist (rationalCustomer p.d j) (facilityCoordinates p.d i) j
    have hz : (customerValue p.d j j:ℝ)=0 := by rw [customerValue,← pairDistance_eq,dist_self]
    change |(customerValue p.d j j:ℝ)-(p.d j i:ℝ)| ≤ _ at hh
    simpa [hz,abs_of_nonneg h0] using hh

noncomputable def input (p : Instance m n) (v : Var m n → ℚ) (hv : feasible v) :
    Input m n (Fin n → ℝ) where
  fee := p.fee
  y i := v (.inl i)
  x j i := v (.inr (j,i))
  d := p.d
  loc := facilityCoordinates p.d
  cli := rationalCustomer p.d
  metric := coords p
  fee0 := p.fee0
  d0 := p.d0
  y0 i := hv.1 _
  y1 := hv.2.1
  x0 j i := hv.1 _
  xy := hv.2.2.1
  row := hv.2.2.2

theorem cost_eq (p : Instance m n) (v : Var m n → ℚ) (hv : feasible v) :
    openLP (input p v hv)+connLP (input p v hv) = -dot (obj p.fee p.d) v := by
  rw [obj_eq,neg_neg]; rfl

end UFL.RationalProblem
