import UFL.AugmentEndpoint

/-! # Identity-preserving physical greedy steps and an arbitrary feasible LP comparator -/

open Finset
open scoped BigOperators

namespace UFL.Augment

/-- A move opens one positive-fee facility, updates every distance by its true minimum, and
    records that site's realized gain/cost ratio. A padding move copies the state at ratio one. -/
def PhysicalStep {m n : ℕ} (d : Fin n → Fin m → ℝ) (fees : Fin m → ℝ)
    (before after : Fin n → ℝ) (fBefore fAfter r : ℝ) : Prop :=
  (∃ i, 0 < fees i ∧ fAfter = fBefore + fees i ∧
    (∀ j, after j = min (before j) (d j i)) ∧
    (∑ j, max (before j - d j i) 0) = r * fees i) ∨
  (r = 1 ∧ fAfter = fBefore ∧ (∀ j, after j = before j))

private theorem step_nearer {m n : ℕ} {d : Fin n → Fin m → ℝ} {fees : Fin m → ℝ}
    {before after : Fin n → ℝ} {fBefore fAfter r : ℝ}
    (s : PhysicalStep d fees before after fBefore fAfter r) (j : Fin n) : after j ≤ before j := by
  rcases s with ⟨i, _, _, near, _⟩ | ⟨_, _, same⟩
  · rw [near]; exact min_le_left _ _
  · rw [same]

private theorem step_fee_gain {m n : ℕ} {d : Fin n → Fin m → ℝ} {fees : Fin m → ℝ}
    {before after : Fin n → ℝ} {fBefore fAfter r : ℝ}
    (s : PhysicalStep d fees before after fBefore fAfter r) :
    0 ≤ fAfter-fBefore ∧ (∑ j, before j) - (∑ j, after j) = r*(fAfter-fBefore) := by
  rcases s with ⟨i, hp, hfee, near, realized⟩ | ⟨_, hfee, same⟩
  · have hgain := opening_gain before (fun j ↦ d j i)
    have hand : after = fun j ↦ min (before j) (d j i) := funext near
    rw [hfee, hand]
    simpa [realized] using And.intro hp.le (hgain.trans realized)
  · rw [hfee, funext same]
    simp

/-- Once the starting solution has the weak bound, every trajectory of true gain-maximizing
    physical moves satisfies the finite-size endpoint. Marginal gains are computed explicitly
    on the input distance matrix. Their monotonicity and the aggregate fractional comparator
    bounds are derived here. A stopped trajectory is extended by identical no-op states. -/
theorem physical_endpoint {m n : ℕ} (delta z : ℝ) (hd : 1 ≤ delta)
    (d : Fin n → Fin m → ℝ) (fee y : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (cost distStar : ℝ) (hcost : cost = ∑ i, fee i * y i)
    (hdistStar : distStar = ∑ j, ∑ i, x j i * d j i)
    (hf : 0 ≤ cost) (hc : 0 ≤ distStar)
    (hx : ∀ j i, 0 ≤ x j i) (hxy : ∀ j i, x j i ≤ y i)
    (hy : ∀ i, 0 ≤ y i) (hrow : ∀ j, ∑ i, x j i = 1)
    (a : ℕ → Fin n → ℝ) (F r : ℕ → ℝ) (hmin : ∀ k, 1 ≤ r k) (hstop : r m = 1)
    (moves : ∀ k, PhysicalStep d fee (a k) (a (k+1)) (F k) (F (k+1)) (r k))
    (best : ∀ k i, (∑ j, max (a k j - d j i) 0) ≤ r k * fee i)
    (hbase : delta*F 0 + (∑ j, a 0 j) ≤
      (1+(1/1000)/((m+1:ℕ):ℝ)) * (delta*cost) +
      ((1+2/Real.exp 1)+(1/1000)/((m+1:ℕ):ℝ))*distStar)
    (hroot : 1+z = 1+2*Real.exp (-(1+z)))
    (hlo : z+(3/100)/((m+1:ℕ):ℝ) ≤ Real.log delta)
    (hhi : Real.log delta ≤ z+(4/100)/((m+1:ℕ):ℝ)) :
    F (m+1) + (∑ j, a (m+1) j) ≤
      (1+z-(1/200)/((m+1:ℕ):ℝ))*(cost+distStar) := by
  have hdesc (k : ℕ) : r (k+1) ≤ r k := by
    rcases moves (k+1) with ⟨i, hp, _, _, realized⟩ | ⟨hend, _, _⟩
    · have hm := residual_cap (a k) (a (k+1)) (fun j ↦ d j i) (r k) (fee i)
        (step_nearer (moves k)) hp (best k i)
      rw [realized, mul_div_cancel_right₀ _ hp.ne'] at hm
      exact hm
    · rw [hend]; exact hmin k
  have hcap (k : ℕ) : (∑ j, a k j)-distStar ≤ r k * cost := by
    rw [hcost, hdistStar]
    exact comparator_cap d (a k) x y fee (r k) hx hxy hy hrow (best k)
  exact trace_endpoint (m+1) (Nat.zero_lt_succ m) delta hd F (fun k ↦ ∑ j, a k j) r
    cost distStar z hf hc hmin hdesc (by simpa using hstop)
    (fun k _ ↦ (step_fee_gain (moves k)).1) (fun k _ ↦ (step_fee_gain (moves k)).2)
    (fun k _ ↦ hcap k) hbase hroot hlo hhi

end UFL.Augment
