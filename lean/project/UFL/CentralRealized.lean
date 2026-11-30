import UFL.RealizedEnvelope
import UFL.CentralAudit
import UFL.MaterializedFeed

namespace UFL.CentralRealized
open UFL.RationalRun UFL.RunCache UFL.ScoreBits UFL.RatHeight UFL.RunHeights UFL.RealizedRounding
open UFL.NumericSchedule UFL.DensePipeline

def executeRounds (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ) (g s : ℚ)
    (U T b : ℕ) (A : Finset (Slot m Δ)) (S : Fin J → Finset (Slot m Δ))
    (hd : ∀ j i, Fits (d j i) b) (hw : ∀ i, Fits (w i) b) (hR : ∀ j, Fits (R j) b)
    (hg : Fits g b) (hs : Fits s b) :
    BinaryRounding.Receipt (runCached d w R g s (degree U T) T (start A S R) T)
      (RealizedRounding.binaryBudget m J Δ U T b) (RealizedRounding.visitBudget m J Δ T+T*CentralAudit.supplement (m*Δ) J (fieldBits U T b (m*Δ))) := by
  let raw := metric d b hd
  let D := raw.distance
  let n := degree U T
  let M := m*Δ
  let u := fieldBits U T b M
  let boot := initialState A S R b hR
  let init := boot.stored.view
  let B := PhaseSupplier.binaryBudget M J n T b
  let V := PhaseSupplier.visitBudget M J
  have hD (a c : Fin m) : Fits (D a c) (2*b+1) := by
    change Fits (raw.store.read a c) _; rw [raw.correct,pair_table_eq]; exact pair_fits _ _ hd _ _
  have hloop (k : ℕ) : loop D d w R g s n T init k=runCached d w R g s n T init k := by
    change loop raw.store.read d w R g s n T init k= _; rw [raw.correct]; exact (frozen_eq _ _ _ _ _ _ _ _ _ _).symm
  let provide (r : ℕ) (hr : r < T) (t : State m J Δ) (ht : t=loop D d w R g s n T init r) :
      BinaryRounding.Supplied (cachedData t D d w R g s n r T) u B V := by
    have hc (j : Fin J) : Fits (t.cap j) (3+b) := by
      rw [ht,hloop,run_cached_eq]; change Fits ((RationalRun.run d w R g s n T boot.stored.view r).cap j) _
      rw [boot.same]; exact start_run_caps A S d w R g s n T b r hR hd j
    have hp : Bounded (cachedData t D d w R g s n r T) u := by
      change Bounded (cachedData t raw.store.read d w R g s n r T) u
      rw [raw.correct,cached_data_eq]; exact data_bounded t d w R g s U T r b hr hg hs hd hw hR hc
    exact MaterializedFeed.build t D d w R g s n T r b u hr hg hs hR hD hp
  let x := CentralAudit.run D d w R g s n T u B V init provide T (Nat.le_refl T)
  exact ⟨x.current,raw.cells+boot.cells+x.binary,x.visits,
    (x.same.trans (hloop T)).trans (congrArg (fun v ↦ runCached d w R g s n T v T) boot.same),
    Nat.add_le_add (Nat.add_le_add raw.limited boot.limited) x.binary_le,by simpa only [RealizedRounding.visitBudget,CentralAudit.stageVisitsAll,Nat.mul_add] using x.visits_le⟩

/-- Accept a previously materialized scale and preparation directly. Every
    scale can invoke this interface with the very same supplied A, S and R. -/
theorem shared (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ) (g s : ℚ)
    (U T b : ℕ) (A : Finset (Slot m Δ)) (S : Fin J → Finset (Slot m Δ))
    (hd : ∀ j i, Fits (d j i) b) (hw : ∀ i, Fits (w i) b) (hR : ∀ j, Fits (R j) b)
    (hg : Fits g b) (hs : Fits s b) :
    let out := CentralRealized.executeRounds d w R g s U T b A S hd hw hR hg hs
    let base := RealizedRounding.executeRounds d w R g s U T b A S hd hw hR hg hs
    out.current.view=base.current.view ∧
      out.binary+out.visits ≤ RealizedRounding.binaryBudget m J Δ U T b+RealizedRounding.visitBudget m J Δ T+
        T*CentralAudit.supplement (m*Δ) J (fieldBits U T b (m*Δ)) := by
  let out := CentralRealized.executeRounds d w R g s U T b A S hd hw hR hg hs
  let base := RealizedRounding.executeRounds d w R g s U T b A S hd hw hR hg hs
  refine ⟨out.same.trans base.same.symm,?_⟩
  simpa only [Nat.add_assoc] using Nat.add_le_add out.binary_le out.visits_le

def atScale (t : Table m j) (v : LPMatrix.Var m j → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hj : 0 < j) (k : ℕ) (hk : k ∈ ScaleGrid.candidates (m+1)) :=
  let U := PrepParams.inverse m
  let T := Complexity.rounds m U
  let p := t.problem
  let P := ExecPipeline.prepare p v hv hm hj
  let b := RawRoundCost.width m (DenseSize.size t)
  let hs := RawRoundCost.inputs t v hv hm hj k hk
  CentralRealized.executeRounds p.d (fun i ↦ ScaleGrid.factor (m+1) k*p.fee i) P.R
    (1/(Complexity.grid m U:ℚ)) (1/(Complexity.stepDen m U:ℚ)) U T b P.A P.S
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2

theorem same (t : Table m j) (v : LPMatrix.Var m j → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hj : 0 < j) (k : ℕ) (hk : k ∈ ScaleGrid.candidates (m+1)) :
    (atScale t v hv hm hj k hk).current.view=(RealizedEnvelope.atScale t v hv hm hj k hk).current.view :=
  (atScale t v hv hm hj k hk).same.trans (RealizedEnvelope.atScale t v hv hm hj k hk).same.symm

end UFL.CentralRealized
