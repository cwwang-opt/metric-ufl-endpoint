import UFL.OuterGreedy
import UFL.OuterTerminal
import UFL.DenseAlgorithm

namespace UFL.OuterScan
open Finset UFL.OuterWord UFL.OuterFormulas UFL.BoundaryMeter
open UFL.RationalProblem UFL.ExecPipeline
open scoped BigOperators
variable {m n b A : ℕ}

def compareLimit (m n b A layout : ℕ) :=
  budget b A (stateLen m n+stateLen m n+1)+2+2*(n+2)*layout

/-- Equality preserves the current incumbent, just as in ScaleGrid.scan. -/
def loop {I : Type*} (p : Instance m n) (dist : ∀ j i,Form b A (p.d j i) 1)
    (fee : ∀ i,Form b A (p.fee i) 1) (make : I → Work (SetGreedy.State m))
    (layout : ℕ) (inc : SetGreedy.State m) : List I → Work (SetGreedy.State m)
  | [] => ⟨inc,0⟩
  | i::is =>
    let next := make i
    let t := test (OuterFormulas.objective p dist fee inc) (OuterFormulas.objective p dist fee next.value)
    let tail := loop p dist fee make layout (if t.value then inc else next.value) is
    ⟨tail.value,next.ticks+(t.ticks+2*(n+2)*layout)+tail.ticks⟩

theorem loop_spec {I : Type*} (p : Instance m n) (dist : ∀ j i,Form b A (p.d j i) 1)
    (fee : ∀ i,Form b A (p.fee i) 1) (make : I → Work (SetGreedy.State m))
    (layout K : ℕ) (hm : ∀ i,(make i).ticks ≤ K) (is : List I) (inc : SetGreedy.State m) :
    (loop p dist fee make layout inc is).value=ScaleGrid.scan (stateCost p) inc (is.map (fun i ↦ (make i).value)) ∧
    (loop p dist fee make layout inc is).ticks ≤ is.length*(K+compareLimit m n b A layout) := by
  induction is generalizing inc with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons i is ih =>
    let next := make i
    let testVal := test (OuterFormulas.objective p dist fee inc) (OuterFormulas.objective p dist fee next.value)
    let best := if testVal.value then inc else next.value
    have hc := test_spec (OuterFormulas.objective p dist fee inc) (OuterFormulas.objective p dist fee next.value)
    have hb : best=(if stateCost p next.value < stateCost p inc then next.value else inc) := by
      by_cases hj : stateCost p inc ≤ stateCost p next.value
      · simp [best,testVal,hc.1,hj,not_lt.mpr hj]
      · simp [best,testVal,hc.1,hj,lt_of_not_ge hj]
    obtain ⟨hval,hcost⟩ := ih best
    constructor
    · change (loop p dist fee make layout best is).value=_
      rw [hval,hb]; rfl
    · have hk : next.ticks+(testVal.ticks+2*(n+2)*layout) ≤ K+compareLimit m n b A layout :=
        Nat.add_le_add (hm i) (Nat.add_le_add_right hc.2 (2*(n+2)*layout))
      change next.ticks+(testVal.ticks+2*(n+2)*layout)+(loop p dist fee make layout best is).ticks ≤
        (is.length+1)*(K+compareLimit m n b A layout)
      exact (Nat.add_le_add hk hcost).trans_eq ((Nat.add_comm _ _).trans (Nat.succ_mul is.length _).symm)

def indices (m : ℕ) := (ScaleGrid.candidates (m+1)).sort (· ≤ ·)

theorem index_mem {m k : ℕ} (hk : k∈indices m) : k∈ScaleGrid.candidates (m+1) := by simpa [indices] using hk

def one (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (hm : 0 < m)
    (dist : ∀ j i,Form b A (p.d j i) 1) (fee : ∀ i,Form b A (p.fee i) 1)
    (rad : ∀ j,Form b A (P.R j) 1) (h5 : ScoreBits.Fits 5 b) (layout k : ℕ)
    (w : ∀ i,Form b A (ScaleGrid.factor (m+1) k*p.fee i) 5)
    (act : Work (Finset (Fin m × Fin (gridSize m)))) : Work (SetGreedy.State m) :=
  let O := OuterTerminal.opened P (grid_pos hm) dist rad w h5 layout act.value
  let s := stateFrom O.value (singletonState hm)
  let r := OuterGreedy.run p dist fee layout s
  ⟨r.value,act.ticks+O.ticks+layout+r.ticks⟩

def oneLimit (m n D b A layout central : ℕ) :=
  central+OuterTerminal.limit m n D b A 5 layout+layout+OuterGreedy.runLimit m n b A layout

theorem one_spec (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (hm : 0 < m)
    (dist : ∀ j i,Form b A (p.d j i) 1) (fee : ∀ i,Form b A (p.fee i) 1)
    (rad : ∀ j,Form b A (P.R j) 1) (h5 : ScoreBits.Fits 5 b) (layout k central : ℕ)
    (w : ∀ i,Form b A (ScaleGrid.factor (m+1) k*p.fee i) 5)
    (act : Work (Finset (Fin m × Fin (gridSize m))))
    (he : act.value=(runState p P (fun i ↦ ScaleGrid.factor (m+1) k*p.fee i)).active) (hc : act.ticks≤central) :
    (one p P hm dist fee rad h5 layout k w act).value=candidate p P hm k ∧
    (one p P hm dist fee rad h5 layout k w act).ticks ≤ oneLimit m n (gridSize m) b A layout central := by
  let f := fun i ↦ ScaleGrid.factor (m+1) k*p.fee i
  let O := OuterTerminal.opened P (grid_pos hm) dist rad w h5 layout act.value
  let s := stateFrom O.value (singletonState hm)
  obtain ⟨ho,oh⟩ := OuterTerminal.opened_spec P (grid_pos hm) dist rad w h5 layout act.value
  obtain ⟨hr,rh⟩ := OuterGreedy.run_spec p dist fee layout s
  have eq := ho.trans (congrArg (ExecTerminal.opened f P (grid_pos hm)) he)
  have ce : s=seed p P hm f := (congrArg (fun S ↦ stateFrom S (singletonState hm)) eq).trans (seed_view p P hm f).symm
  exact ⟨hr.trans (congrArg (GreedyExec.run p.d p.fee) ce),
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hc oh) layout) rh⟩

def scan (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (hm : 0 < m)
    (dist : ∀ j i,Form b A (p.d j i) 1) (fee : ∀ i,Form b A (p.fee i) 1)
    (rad : ∀ j,Form b A (P.R j) 1) (h5 : ScoreBits.Fits 5 b) (layout : ℕ)
    (w : ∀ k∈indices m,∀ i,Form b A (ScaleGrid.factor (m+1) k*p.fee i) 5)
    (act : ∀ k, k∈indices m → Work (Finset (Fin m × Fin (gridSize m)))) : Work (SetGreedy.State m) :=
  let xs := indices m
  let make := fun (k : {i // i∈xs}) ↦ one p P hm dist fee rad h5 layout k.val (w k.val k.property) (act k.val k.property)
  let t := loop p dist fee make layout (singletonState hm) xs.attach
  ⟨t.value,t.ticks+layout⟩

def scanLimit (m n D b A layout central : ℕ) :=
  (2000*(m+1)+1)*(oneLimit m n D b A layout central+compareLimit m n b A layout)+layout

theorem scan_spec (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (hm : 0 < m)
    (dist : ∀ j i,Form b A (p.d j i) 1) (fee : ∀ i,Form b A (p.fee i) 1)
    (rad : ∀ j,Form b A (P.R j) 1) (h5 : ScoreBits.Fits 5 b) (layout central : ℕ)
    (w : ∀ k∈indices m,∀ i,Form b A (ScaleGrid.factor (m+1) k*p.fee i) 5)
    (act : ∀ k, k∈indices m → Work (Finset (Fin m × Fin (gridSize m))))
    (he : ∀ k (hk : k∈indices m),(act k hk).value=(runState p P (fun i ↦ ScaleGrid.factor (m+1) k*p.fee i)).active)
    (hc : ∀ k (hk : k∈indices m),(act k hk).ticks ≤ central) :
    (scan p P hm dist fee rad h5 layout w act).value=ExecPipeline.scan p P hm ∧
    (scan p P hm dist fee rad h5 layout w act).ticks ≤ scanLimit m n (gridSize m) b A layout central := by
  let xs := indices m
  let make := fun (k : {i // i∈xs}) ↦ one p P hm dist fee rad h5 layout k.val (w k.val k.property) (act k.val k.property)
  have spec (k : {i // i∈xs}) := one_spec p P hm dist fee rad h5 layout k.val central
    (w k.val k.property) (act k.val k.property) (he k.val k.property) (hc k.val k.property)
  obtain ⟨ev,rh⟩ := loop_spec p dist fee make layout _ (fun k ↦ (spec k).2) xs.attach (singletonState hm)
  have mape : (xs.attach.map (fun i ↦ (make i).value))=xs.map (candidate p P hm) := by
    simp only [(show (fun i ↦ (make i).value)=(fun i ↦ candidate p P hm i.val) from funext (fun i ↦ (spec i).1))]
    exact List.attach_map_val
  have hl : xs.attach.length=2000*(m+1)+1 := by simp [xs,indices,ScaleGrid.candidate_count]
  rw [hl] at rh
  exact ⟨ev.trans (congrArg (ScaleGrid.scan (stateCost p) (singletonState hm)) mape),Nat.add_le_add_right rh layout⟩

end UFL.OuterScan
