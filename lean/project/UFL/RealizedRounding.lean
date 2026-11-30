import UFL.PhaseSupplier
import UFL.FacilityDistanceCost

/-! The complete binary numerical implementation of the rounding loop, from
    physical rational distance and fee tables to the chosen terminal state.
    Structural comparison counts use the list model of the supplier. -/
namespace UFL.RealizedRounding
open UFL.RationalRun UFL.RunCache UFL.ScoreBits UFL.RatHeight UFL.RunHeights
open UFL.ScalarProgram UFL.NumericSchedule

def metricFee (m J b : ℕ) := m*(m*((8*J+1)*perGate ((8*J+1)*(b+1))))

structure MetricStore (m : ℕ) where
  rows : _root_.Vector (_root_.Vector (ℚ × ℕ) m) m

@[noinline] def MetricStore.read (x : MetricStore m) (i k : Fin m) : ℚ := x.rows[i.val][k.val].1

@[noinline] def MetricStore.total (x : MetricStore m) : ℕ := ∑ i : Fin m, ∑ k : Fin m, x.rows[i.val][k.val].2

structure MetricCache (d : Fin J → Fin m → ℚ) (b : ℕ) where
  store : MetricStore m
  cells : ℕ
  correct : store.read=pairTable d
  limited : cells ≤ metricFee m J b

@[noinline] def MetricCache.distance {d : Fin J → Fin m → ℚ} (x : MetricCache d b) : Fin m → Fin m → ℚ := x.store.read

@[noinline] def metric (d : Fin J → Fin m → ℚ) (b : ℕ) (hd : ∀ j i, Fits (d j i) b) : MetricCache d b := by
  let sites := List.finRange J
  let L := 8*J+1
  let calcPair (i k : Fin m) : ℚ × ℕ :=
    let e := FacilityDistanceCost.pair d i k sites
    let hl : size e ≤ L := by simp [e,FacilityDistanceCost.pair_size,L,sites]
    let a := execute b (L*(b+1)) e (FacilityDistanceCost.pair_leaves _ _ _ _ _ hd) (Nat.mul_le_mul_right _ hl)
    (a.value,a.cells)
  let tab := _root_.Vector.ofFn (fun i ↦ _root_.Vector.ofFn (calcPair i))
  have hspec (i k : Fin m) : (calcPair i k).1=MetricFeatures.pairDistance d i k ∧
      (calcPair i k).2 ≤ L*perGate (L*(b+1)) := by
    simp only [calcPair]; exact ⟨(execute _ _ _ _ _).correct.trans (FacilityDistanceCost.pair_value _ _ _ _ (fun j ↦ List.mem_finRange j)),
      (execute_cost _ _ _ _ _).trans (Nat.mul_le_mul_right _ (by simp [L,FacilityDistanceCost.pair_size,sites]))⟩
  let store : MetricStore m := ⟨tab⟩
  refine ⟨store,store.total,?_,?_⟩
  · funext i k; simpa [MetricStore.read,store,tab,pairTable,table_eq] using (hspec i k).1
  · calc
      store.total ≤ ∑ _i : Fin m, ∑ _k : Fin m, L*perGate (L*(b+1)) := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun k _ ↦ by simpa [store,tab] using (hspec i k).2
      _ = _ := by simp [L,metricFee]

structure Initial (A : Finset (Slot m Δ)) (S : Fin J → Finset (Slot m Δ)) (R : Fin J → ℚ) (b : ℕ) where
  stored : Frozen m J Δ
  cells : ℕ
  same : stored.view=start A S R
  limited : cells ≤ J*RationalWork.allowance (b+3+1)

@[noinline] def startCaps (vals : _root_.Vector (ℚ × ℕ) J) :=
  (vals.map Prod.fst,∑ j : Fin J, vals[j.val].2)

@[noinline] def initialState (A : Finset (Slot m Δ)) (S : Fin J → Finset (Slot m Δ)) (R : Fin J → ℚ) (b : ℕ)
    (hR : ∀ j, Fits (R j) b) : Initial A S R b := by
  have h5 : Fits (5:ℚ) (b+3) := fits_mono (by unfold Fits; decide +kernel : Fits (5:ℚ) 3) (by omega)
  let entry (j : Fin J) := RationalSetupCost.times (b+3) 5 (R j) h5 (fits_mono (hR j) (by omega))
  let vals := _root_.Vector.ofFn (fun j ↦ ((entry j).value,(entry j).cells))
  let caps := startCaps vals
  refine ⟨⟨A,_root_.Vector.ofFn S,caps.1⟩,caps.2,?_,?_⟩
  · simp only [Frozen.view,start,State.mk.injEq,table_eq,true_and]
    exact ⟨by funext j; simp [Vector.get_eq_getElem],by funext j; simp [caps,startCaps,vals,Vector.get_eq_getElem,(entry j).correct]⟩
  · calc
      caps.2 ≤ ∑ _j : Fin J, RationalWork.allowance (b+3+1) := by
        change (∑ j : Fin J, vals[j.val].2) ≤ _
        apply Finset.sum_le_sum
        intro j _
        simp only [vals,Vector.getElem_ofFn]
        exact RationalSetupCost.times_cost (b+3) 5 (R j) h5 (fits_mono (hR j) (by omega))
      _ = _ := by simp

def binaryBudget (m J Δ U T b : ℕ) :=
  let M := m*Δ
  let n := degree U T
  metricFee m J b+J*RationalWork.allowance (b+3+1)+T*(PhaseSupplier.binaryBudget M J n T b+BinaryRounding.stageBits M J (fieldBits U T b M))

def visitBudget (m J Δ T : ℕ) :=
  let M := m*Δ
  T*(PhaseSupplier.visitBudget M J+BinaryRounding.stageVisits M J Δ)

def executeRounds (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ) (g s : ℚ)
    (U T b : ℕ) (A : Finset (Slot m Δ)) (S : Fin J → Finset (Slot m Δ))
    (hd : ∀ j i, Fits (d j i) b) (hw : ∀ i, Fits (w i) b) (hR : ∀ j, Fits (R j) b)
    (hg : Fits g b) (hs : Fits s b) :
    BinaryRounding.Receipt (runCached d w R g s (degree U T) T (start A S R) T)
      (binaryBudget m J Δ U T b) (visitBudget m J Δ T) := by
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
    exact PhaseSupplier.build t D d w R g s n T r b u hr hg hs hR hD hp
  let x := BinaryRounding.run D d w R g s n T u B V init provide T (Nat.le_refl T)
  exact ⟨x.current,raw.cells+boot.cells+x.binary,x.visits,
    (x.same.trans (hloop T)).trans (congrArg (fun v ↦ runCached d w R g s n T v T) boot.same),
    Nat.add_le_add (Nat.add_le_add raw.limited boot.limited) x.binary_le,x.visits_le⟩

theorem end_to_end (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ) (g s : ℚ)
    (U T b : ℕ) (A : Finset (Slot m Δ)) (S : Fin J → Finset (Slot m Δ))
    (hd : ∀ j i, Fits (d j i) b) (hw : ∀ i, Fits (w i) b) (hR : ∀ j, Fits (R j) b)
    (hg : Fits g b) (hs : Fits s b) :
    let a := executeRounds d w R g s U T b A S hd hw hR hg hs
    a.current.view=runCached d w R g s (degree U T) T (start A S R) T ∧
      a.binary ≤ binaryBudget m J Δ U T b ∧ a.visits ≤ visitBudget m J Δ T :=
  ⟨(executeRounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).same,
   (executeRounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).binary_le,(executeRounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).visits_le⟩

end UFL.RealizedRounding
