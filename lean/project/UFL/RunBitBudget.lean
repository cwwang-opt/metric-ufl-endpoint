import UFL.RunHeights
import UFL.PrepParams

/-! Substitute the actual pruning grid, time schedule, and true reachable
    physical state in the operand-height theorem for *both* tentative bit scores. -/

namespace UFL.RunBitBudget

open UFL.RationalRun UFL.RunHeights UFL.ScoreBits UFL.RatHeight UFL.NumericSchedule
open UFL.Complexity hiding Fits
open UFL.DeRand

def gridUpper (m U : ℕ) := sideBound m U*sideBound m U
def totalSlots (m U : ℕ) := m*gridUpper m U
def rawBits (m U b : ℕ) := b+gridUpper m U+stepBound m U+1
def maximumHeight (m J U b : ℕ) :=
  let M := totalSlots m U
  let u := fieldBits U (roundBound m U) (rawBits m U b) M
  scoreBits M J u

private theorem inverse_den_fits (d k : ℕ) (hd : d ≤ k) : Fits (1/(d:ℚ)) k := by
  have h := div_fits fits_one (nat_fits d k (hd.trans (Nat.le_of_lt Nat.lt_two_pow_self)))
  simpa using h

private theorem field_monotone (U b : ℕ) {T T' M M' : ℕ} (ht : T ≤ T') (hm : M ≤ M') :
    fieldBits U T b M ≤ fieldBits U T' b M' := by
  unfold fieldBits initialBits clkBits UFL.ClockBits.coeffBits UFL.ClockBits.seriesBits
    UFL.ClockBits.termBits UFL.TaperHeight.marginalBits UFL.TaperHeight.candidateBits
    UFL.TaperHeight.breakBits degree
  gcongr

private theorem score_monotone (J : ℕ) {M M' u u' : ℕ} (hm : M ≤ M') (hu : u ≤ u') :
    scoreBits M J u ≤ scoreBits M' J u' := by
  unfold scoreBits rowBits; dsimp only; gcongr

theorem scheduled_height (m J U b : ℕ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (A : Finset (Slot m (grid m U))) (S : Fin J → Finset (Slot m (grid m U)))
    (hd : ∀ j i, Fits (d j i) b) (hw : ∀ i, Fits (w i) b) (hR : ∀ j, Fits (R j) b)
    (r : ℕ) (hr : r+1 ≤ rounds m U) :
    let Δ := grid m U
    let T := rounds m U
    let g := 1/(Δ:ℚ)
    let s := 1/(stepDen m U:ℚ)
    let n := degree U T
    let t := run d w R g s n T (start A S R) r
    let p := data t d w R g s n r T
    ∀ (z : Option (Fin t.active.card)) (ks : List (Fin t.active.card)) (i : Fin t.active.card) (bit : Bool),
      let f := (p.source z).value
      Fits (f (setAt (greedyBy f ks (p.remaining z)) i (bitVal bit))) (maximumHeight m J U b) := by
  let Δ := grid m U
  let T := rounds m U
  let g : ℚ := 1/Δ
  let s : ℚ := 1/(stepDen m U:ℚ)
  let n := degree U T
  let k := rawBits m U b
  let t := run d w R g s n T (start A S R) r
  let p := data t d w R g s n r T
  have hG : Δ ≤ gridUpper m U := grid_polynomial m U
  have hb : b ≤ k := by unfold k rawBits; omega
  have hg : Fits g k := inverse_den_fits Δ k (hG.trans (by unfold k rawBits; omega))
  have hs : Fits s k := inverse_den_fits _ k ((step_polynomial m U).trans (by unfold k rawBits; omega))
  have hd' := fun j i ↦ fits_mono (hd j i) hb
  have hR' := fun j ↦ fits_mono (hR j) hb
  have hc := start_run_caps A S d w R g s n T k r hR' hd'
  have hfields := data_bounded t d w R g s U T r k hr hg hs hd' (fun i ↦ fits_mono (hw i) hb) hR' hc
  have hM : m*Δ ≤ totalSlots m U := Nat.mul_le_mul_left m hG
  have hscore := score_monotone J hM (field_monotone U k (rounds_polynomial m U) hM)
  change ∀ (z : Option (Fin t.active.card)) (ks : List (Fin t.active.card)) (i : Fin t.active.card) (bit : Bool),
    UFL.ScoreBits.Fits ((p.source z).value (setAt (greedyBy (p.source z).value ks (p.remaining z)) i (bitVal bit))) _
  intro z ks i bit
  exact fits_mono (prefix_score p _ (m*Δ) hfields (UFL.RunCounts.active_cap t) z ks i bit) hscore

/-- Direct comparison of any two candidate scores computed under the same
    schedule uses cross-products with twice the advertised exponent bound. -/
theorem score_compare (m J U b : ℕ) (x y : ℚ) (hx : Fits x (maximumHeight m J U b))
    (hy : Fits y (maximumHeight m J U b)) :
    x.num.natAbs*y.den ≤ 2^(2*maximumHeight m J U b) ∧
      y.num.natAbs*x.den ≤ 2^(2*maximumHeight m J U b) := by
  simpa [two_mul] using UFL.TaperHeight.comparison_products hx hy

end UFL.RunBitBudget
