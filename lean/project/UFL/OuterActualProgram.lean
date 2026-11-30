import UFL.OuterShared
import UFL.RawRoundCost
import UFL.InputEnvelope

/-! After a feasible LP point has been supplied, prepare the grid once, then
    reuse those rows and radii for every concrete central rounding run. -/
namespace UFL.OuterActual
open UFL.DensePipeline UFL.DenseEndpoint UFL.ExecPipeline UFL.PolynomialEnvelope UFL.OuterAssembly UFL.ScoreBits

variable {m n : ℕ}

def centralSize (m n base layout : ℕ) := OuterPrice.capacity layout
  (OuterShared.coreBits m n (RawRoundCost.width m base)) (OuterShared.coreVisits m n)
  (InputEnvelope.scheduledWidth m n base)

theorem height_le_centralSize (m n base layout : ℕ) :
    4*(InputEnvelope.scheduledWidth m n base+2) ≤ centralSize m n base layout :=
  OuterPrice.height_le .. 

theorem layout_le_centralSize (m n base layout : ℕ) : layout ≤ centralSize m n base layout :=
  OuterPrice.layout_le ..

def scale (t : Table m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared t.problem v)
    (raw : ℕ) {b A : ℕ} (data : Inputs t.problem P b A)
    (guards : ∀ k, k∈OuterScan.indices m →
        (∀ j i,Fits (t.problem.d j i) raw) ∧ (∀ i,Fits (ScaleGrid.factor (m+1) k*t.problem.fee i) raw) ∧
        (∀ j,Fits (P.R j) raw) ∧ Fits (1/(gridSize m:ℚ)) raw ∧
        Fits (1/(Complexity.stepDen m (PrepParams.inverse m):ℚ)) raw)
    (layout visitPrice k : ℕ) (hk : k∈OuterScan.indices m) :=
  let h := guards k hk
  OuterShared.stage t.problem P (fun i ↦ ScaleGrid.factor (m+1) k*t.problem.fee i)
    (data.weighted k hk) raw layout visitPrice h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[noinline] def runPrepared (t : Table m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) (P : Prepared t.problem v) (hp : P=prepare t.problem v hv hm hn) :
    BoundaryMeter.Work (Output m n) := by
  let base := DenseSize.size t
  let raw := RawRoundCost.width m base
  let b := width m base
  let L := layoutPrice m n (gridSize m) b
  let price := OuterPrice.storePrice (centralSize m n base L)
  let facts := DenseSize.covers t (Or.inr hm)
  have hf := facts.2.2.1
  have hd := facts.2.2.2
  have hr : ∀ j,Fits (P.R j) base := by rw [hp]; exact BoundaryHeight.prepare_radius_fits t.problem v hv hm hn base hd
  let readers := fromTable t P base hd hf hr
  let guards k (hk : k∈OuterScan.indices m) := RawRoundCost.inputs t v hv hm hn k (OuterScan.index_mem hk)
  let run := scale t P raw readers (by rw [hp]; exact guards) L price
  exact finish t.problem P hm readers L run

def run (t : Table m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) : BoundaryMeter.Work (Output m n) :=
  runPrepared t v hv hm hn (prepare t.problem v hv hm hn) rfl

theorem prepared_spec (t : Table m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) (P : Prepared t.problem v) (hp : P=prepare t.problem v hv hm hn) :
    let base := DenseSize.size t
    let raw := RawRoundCost.width m base
    let b := width m base
    let A := accesses m n b
    let D := gridSize m
    let L := layoutPrice m n D b
    let price := OuterPrice.storePrice (centralSize m n base L)
    let cap := OuterShared.stageLimit m n raw b A L price
    (runPrepared t v hv hm hn P hp).value = pack (solution t.problem (ExecPipeline.scan t.problem P hm)) ∧
    (runPrepared t v hv hm hn P hp).ticks ≤ finishLimit m n D b A L cap := by
  let base := DenseSize.size t
  let raw := RawRoundCost.width m base
  let b := width m base
  let L := layoutPrice m n (gridSize m) b
  let price := OuterPrice.storePrice (centralSize m n base L)
  let facts := DenseSize.covers t (Or.inr hm)
  have hf := facts.2.2.1
  have hd := facts.2.2.2
  have hr : ∀ j,Fits (P.R j) base := by rw [hp]; exact BoundaryHeight.prepare_radius_fits t.problem v hv hm hn base hd
  let data := fromTable t P base hd hf hr
  let guards (k : ℕ) (hk : k∈OuterScan.indices m) :
      (∀ j i,Fits (t.problem.d j i) raw) ∧ (∀ i,Fits (ScaleGrid.factor (m+1) k*t.problem.fee i) raw) ∧
      (∀ j,Fits (P.R j) raw) ∧ Fits (1/(gridSize m:ℚ)) raw ∧
      Fits (1/(Complexity.stepDen m (PrepParams.inverse m):ℚ)) raw := by
    rw [hp]; exact RawRoundCost.inputs t v hv hm hn k (OuterScan.index_mem hk)
  let active := scale t P raw data guards L price
  have spec k (hk : k∈OuterScan.indices m) := OuterShared.stage_spec t.problem P
    (fun i ↦ ScaleGrid.factor (m+1) k*t.problem.fee i) (data.weighted k hk) raw L price
    (guards k hk).1 (guards k hk).2.1 (guards k hk).2.2.1 (guards k hk).2.2.2.1 (guards k hk).2.2.2.2
  exact finish_spec t.problem P hm data L _ active (fun k hk ↦ (spec k hk).1) (fun k hk ↦ (spec k hk).2)

theorem correctPrepared (t : Table m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) (P : Prepared t.problem v) (hp : P=prepare t.problem v hv hm hn) :
    (runPrepared t v hv hm hn P hp).value = pack (solution t.problem (ExecPipeline.scan t.problem P hm)) :=
  (prepared_spec t v hv hm hn P hp).1

theorem correct (t : Table m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) :
    let p := t.problem
    let P := prepare p v hv hm hn
    (run t v hv hm hn).value = pack (solution p (ExecPipeline.scan p P hm)) :=
  (prepared_spec t v hv hm hn (prepare t.problem v hv hm hn) rfl).1

#print axioms correctPrepared
end UFL.OuterActual
