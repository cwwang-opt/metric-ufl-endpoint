import UFL.ScoreOperands
import UFL.RunCache

/-! The peak intermediate bound applies to actual rows and both tentative
    bits of a reachable, cached physical state, including a discarded option. -/
namespace UFL.PhysicalOperands
open UFL.DeRand UFL.Controller UFL.ScoreBits UFL.RatHeight UFL.RunHeights
open UFL.RationalRun UFL.ScoreOperands UFL.NumericSchedule UFL.StepCounts

private theorem min_fits (x y : ℚ) (b : ℕ) (hx : Fits x b) (hy : Fits y b) : Fits (min x y) b := by
  rcases le_total x y with h|h
  · simpa [min_eq_left h] using hx
  · simpa [min_eq_right h] using hy

def objectiveTree (p : Data N J) (z : Option (Fin N)) (v : DeRand.Vector N) :=
  stageTree (p.baseFee z) p.fees (p.rows z) v

def objectiveWidth (N J u : ℕ) := (2*scoreCost N J N+1)*(2*u+2)

theorem control_operands (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N))
    (j : Fin J) (i : Fin N) : Fits (p.retain j*p.d j i) (2*u) ∧
      Fits (p.s*p.g) (2*u) ∧ Fits (p.probability z) (N+2*u+1) ∧
      Fits (p.newCap z j) u := by
  have prod := mul_fits hp.s hp.g
  have hsg : Fits (p.s*p.g) (2*u) := by simpa [two_mul] using prod
  refine ⟨by simpa [two_mul] using mul_fits (hp.retain j) (hp.d j i),hsg,?_,?_⟩
  · cases z with
    | none =>
      have hn := nat_fits N N (Nat.le_of_lt Nat.lt_two_pow_self)
      simpa [Data.probability] using sub_fits fits_one (mul_fits hn hsg)
    | some h => exact fits_mono hsg (by omega)
  · cases z with
    | none => exact hp.cap j
    | some h => exact min_fits _ _ _ (hp.cap j) (hp.d j h)

theorem objective_peak (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N≤M)
    (z : Option (Fin N)) (v : DeRand.Vector N) (hv : ∀ i, Fits (v i) (2*u+1)) :
    All (objectiveWidth M J u) (objectiveTree p z v) := by
  let b := 2*u+1
  have hu : u ≤ b := by dsimp [b]; omega
  have hf : Fits (p.baseFee z) b := by
    cases z with | none => exact zero_b _ | some i => exact fits_mono (hp.fee i) hu
  have hw : ∀ t ∈ p.fees, Fits t.2 b := by
    intro t ht; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact fits_mono (mul_fits hp.g (hp.fee i)) (by dsimp [b]; omega)
  have hrows : ∀ r ∈ p.rows z, SizedRow r M b := by
    intro r hr; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    refine ⟨(UFL.RunCounts.sites_length p z j).trans hN,?_,fits_mono hp.K hu,fits_mono hp.B hu,
      ?_,fits_mono (hp.tail j) hu⟩
    · intro c hc; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      exact ⟨fits_mono hp.g hu,fits_mono (mul_fits hp.g (hp.d j i)) (by dsimp [b]; omega)⟩
    · cases z with
      | none => exact fits_mono (hp.cap j) hu
      | some i => exact fits_mono (min_fits _ _ _ (hp.cap j) (hp.d j i)) hu
  apply all_mono _ _ (stage_operands (p.baseFee z) p.fees (p.rows z) v M b hf hw hrows hv)
  simp only [Data.fees,Data.rows,List.length_map,List.length_finRange,objectiveWidth,scoreCost,b]
  gcongr

theorem reachable_peak (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ) (g s : ℚ)
    (u T b r : ℕ) (hr : r+1≤T) (A : Finset (Slot m Δ)) (S : Fin J → Finset (Slot m Δ))
    (hd : ∀ j i, Fits (d j i) b) (hw : ∀ i, Fits (w i) b) (hR : ∀ j, Fits (R j) b)
    (hg : Fits g b) (hs : Fits s b) :
    let n := degree u T
    let t := UFL.RunCache.runCached d w R g s n T (start A S R) r
    let p := UFL.RunCache.cachedData t (UFL.RunCache.pairTable d) d w R g s n r T
    ∀ (z : Option (Fin t.active.card)) (ks : List (Fin t.active.card)) (i : Fin t.active.card) (a : Bool),
      let G := (p.source z).value
      All (objectiveWidth (m*Δ) J (fieldBits u T b (m*Δ)))
        (objectiveTree p z (setAt (greedyBy G ks (p.remaining z)) i (bitVal a))) := by
  let n := degree u T
  let t := UFL.RunCache.runCached d w R g s n T (start A S R) r
  let p := UFL.RunCache.cachedData t (UFL.RunCache.pairTable d) d w R g s n r T
  let H := fieldBits u T b (m*Δ)
  have hc : ∀ j, Fits (t.cap j) (3+b) := by
    dsimp only [t]; rw [UFL.RunCache.run_cached_eq]
    exact start_run_caps A S d w R g s n T b r hR hd
  have hp : Bounded p H := by
    dsimp only [p]; rw [UFL.RunCache.cached_data_eq]
    exact data_bounded t d w R g s u T r b hr hg hs hd hw hR hc
  change ∀ (z : Option (Fin t.active.card)) (ks : List (Fin t.active.card)) (i : Fin t.active.card) (a : Bool),
    All _ (objectiveTree p z (setAt (greedyBy (p.source z).value ks (p.remaining z)) i (bitVal a)))
  intro z ks i a
  apply objective_peak p H (m*Δ) hp (UFL.RunCounts.active_cap t)
  exact set_fits _ i a _ (UFL.StageBudget.conditional_vector_fits _ _ _ _ (remaining_fits p H hp z))

end UFL.PhysicalOperands
