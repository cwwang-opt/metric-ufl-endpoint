import UFL.ControllerPrice
import UFL.OuterActualProgram

/-! The exact price passed by the outer program covers a batch of accesses
    to the complete numeric controller at every reachable physical state. -/
namespace UFL.PhysicalStoreBound
open UFL.ControllerFields UFL.ControllerTape UFL.DensePipeline UFL.ExecPipeline UFL.RationalRun
open UFL.RunCache UFL.ScoreBits UFL.RunHeights UFL.NumericSchedule
open UFL.Complexity hiding Fits
variable {m n : ℕ}

theorem at_round (t : Table m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) (k : ℕ) (hk : k∈ScaleGrid.candidates (m+1)) (r : ℕ)
    (hr : r+1 ≤ rounds m (PrepParams.inverse m)) :
    let B := DenseSize.size t
    let U := PrepParams.inverse m
    let T := rounds m U
    let D := grid m U
    let p := t.problem
    let P := prepare p v hv hm hn
    let w := fun i ↦ ScaleGrid.factor (m+1) k*p.fee i
    let g : ℚ := 1/(D:ℚ)
    let s : ℚ := 1/(stepDen m U:ℚ)
    let state := runCached p.d w P.R g s (degree U T) T (start P.A P.S P.R) r
    let data := cachedData state (pairTable p.d) p.d w P.R g s (degree U T) r T
    let u := ControllerReachable.fieldWidth m B
    let b := OuterAssembly.width m B
    let Z := OuterActual.centralSize m n B (OuterAssembly.layoutPrice m n D b)
    ∀ ks : List (Key state.active.card n),ks.length ≤ Z^2 →
      let out := ControllerTape.read data u ks
      out.answers.map (RationalStorage.decodeField (u+1))=ks.map (fun j ↦ ((field data j).num,(field data j).den)) ∧
        out.ticks ≤ OuterPrice.storePrice Z := by
  intro B U T D p P w g s state data u b Z ks count
  obtain ⟨hd,hw,hR,hg,hs⟩ := RawRoundCost.inputs t v hv hm hn k hk
  have caps (j : Fin n) : Fits (state.cap j) (3+RawRoundCost.width m B) := by
    dsimp only [state]; rw [run_cached_eq]
    exact start_run_caps P.A P.S p.d w P.R g s (degree U T) T _ r hR hd j
  have hp : Bounded data u := by
    dsimp only [data]; rw [cached_data_eq]
    exact data_bounded state p.d w P.R g s U T r (RawRoundCost.width m B) hr hg hs hd hw hR caps
  exact ControllerPrice.batch data m D b u (InputEnvelope.scheduledWidth m n B)
    (OuterShared.coreBits m n (RawRoundCost.width m B)) (OuterShared.coreVisits m n) hp
    (RunCounts.active_cap state) (ControllerReachable.width_le m n B) ks count

#print axioms at_round
end UFL.PhysicalStoreBound
