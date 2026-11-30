import UFL.BoundaryHeight
import UFL.DenseSize
import UFL.CachedExecution
import UFL.PhysicalOperands
import UFL.RunBitBudget

namespace UFL.RawRoundCost
open UFL.DensePipeline UFL.ScoreBits UFL.RatHeight UFL.RationalRun UFL.ExecPipeline
open UFL.Complexity hiding Fits
open UFL.NumericSchedule UFL.ScoreOperands UFL.PhysicalOperands
variable {m n : ℕ}

def scaledWidth (m b : ℕ) := 3*ScaleGrid.denom (m+1)+3*ScaleGrid.denom (m+1)+b
def width (m b : ℕ) := RunBitBudget.rawBits m (PrepParams.inverse m) (scaledWidth m b)

theorem inputs (t : Table m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) (k : ℕ) (hk : k ∈ ScaleGrid.candidates (m+1)) :
    let p := t.problem
    let U := PrepParams.inverse m
    let P := prepare p v hv hm hn
    let b := width m (DenseSize.size t)
    (∀ j i,Fits (p.d j i) b) ∧ (∀ i,Fits (ScaleGrid.factor (m+1) k*p.fee i) b) ∧
      (∀ j,Fits (P.R j) b) ∧ Fits (1/(grid m U:ℚ)) b ∧ Fits (1/(stepDen m U:ℚ)) b := by
  let p := t.problem
  let U := PrepParams.inverse m
  let B := DenseSize.size t
  let b := width m B
  obtain ⟨_,_,hf,hd⟩ := DenseSize.covers t (Or.inr hm)
  have hw : scaledWidth m B ≤ b := by unfold b width RunBitBudget.rawBits; omega
  have hb : B ≤ b := (show B ≤ scaledWidth m B by unfold scaledWidth; omega).trans hw
  have hinv (d : ℕ) (h : d ≤ b) : Fits (1/(d:ℚ)) b := by
    simpa only [Nat.zero_add] using div_fits fits_one (nat_fits d b (h.trans (Nat.le_of_lt Nat.lt_two_pow_self)))
  have hgrid : grid m U ≤ RunBitBudget.gridUpper m U := grid_polynomial m U
  have hden : stepDen m U ≤ stepBound m U := step_polynomial m U
  refine ⟨fun j i => fits_mono (hd j i) hb,fun i => fits_mono (BoundaryHeight.scaled_fee_fits _ _ hk _ _ (hf i)) hw,
    fun j => fits_mono (BoundaryHeight.prepare_radius_fits p v hv hm hn B hd j) hb,?_,?_⟩
  · apply hinv; apply hgrid.trans; unfold b width RunBitBudget.rawBits U; omega
  · apply hinv; apply hden.trans; unfold b width RunBitBudget.rawBits U; omega

def measured (p : RationalProblem.Instance m n) {v : LPMatrix.Var m n → ℚ}
    (P : Prepared p v) (w : Fin m → ℚ) :=
  let U := PrepParams.inverse m
  let T := rounds m U
  let g : ℚ := 1/(grid m U:ℚ)
  let s : ℚ := 1/(stepDen m U:ℚ)
  CachedExecution.runMeter (RunCache.pairTable p.d) p.d w P.R g s (degree U T) T (start P.A P.S P.R) T

theorem measured_eq (p : RationalProblem.Instance m n) {v : LPMatrix.Var m n → ℚ}
    (P : Prepared p v) (w : Fin m → ℚ) :
    (measured p P w).1.view=runState p P w ∧ (measured p P w).2 ≤ 3*RunBudget.scheduleWork m n (PrepParams.inverse m) :=
  CachedExecution.scheduled_meter m n (PrepParams.inverse m) p.d w P.R (start P.A P.S P.R)

/-- The operand-size certificate evaluates every intermediate in the actual score expression,
for the original binary fees, original distance table, and each enumerated scale. -/
theorem operands (t : Table m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) (k : ℕ) (hk : k ∈ ScaleGrid.candidates (m+1)) (r : ℕ)
    (hr : r+1 ≤ rounds m (PrepParams.inverse m)) :
    let p := t.problem
    let U := PrepParams.inverse m
    let T := rounds m U
    let P := prepare p v hv hm hn
    let D := grid m U
    let b := width m (DenseSize.size t)
    let w := fun i => ScaleGrid.factor (m+1) k*p.fee i
    let g : ℚ := 1/(D:ℚ)
    let s : ℚ := 1/(stepDen m U:ℚ)
    let state := RunCache.runCached p.d w P.R g s (degree U T) T (start P.A P.S P.R) r
    let data := RunCache.cachedData state (RunCache.pairTable p.d) p.d w P.R g s (degree U T) r T
    ∀ (z : Option (Fin state.active.card)) (ks : List (Fin state.active.card)) (i : Fin state.active.card) (a : Bool),
      let G := (data.source z).value
      All (objectiveWidth (m*D) n (RunHeights.fieldBits U T b (m*D)))
        (objectiveTree data z (DeRand.setAt (DeRand.greedyBy G ks (data.remaining z)) i (DeRand.bitVal a))) := by
  obtain ⟨hd,hw,hR,hg,hs⟩ := inputs t v hv hm hn k hk
  exact reachable_peak _ _ _ _ _ _ _ _ r hr _ _ hd hw hR hg hs

end UFL.RawRoundCost
