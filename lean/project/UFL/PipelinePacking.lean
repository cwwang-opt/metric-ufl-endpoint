import UFL.RawRoundCost
import UFL.TerminalMeter
import UFL.BoundaryObjective

/-! A joint execution of the cached run, terminal ball packing, greedy augmentation and
the scale scan. The counter aggregates the component-specific units (charged run operations,
ball rank and disjointness probes, augmentation distance reads, and objective table reads). -/
namespace UFL.PipelineMeter
open Finset UFL.BoundaryMeter UFL.ExecPipeline UFL.RationalProblem
variable {m n : ℕ}

def packing (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (hm : 0 < m)
    (w : Fin m → ℚ) (A : Finset (Fin m × Fin (gridSize m))) : Work (Finset (Fin m)) :=
  TerminalMeter.opened w P (grid_pos hm) A

def packLimit (m n : ℕ) := TerminalMeter.budget m n (RunBudget.gridCap m (PrepParams.inverse m))

theorem budget_mono (m n : ℕ) {d e : ℕ} (h : d ≤ e) :
    TerminalMeter.budget m n d ≤ TerminalMeter.budget m n e := by
  unfold TerminalMeter.budget
  gcongr

theorem packing_spec (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (hm : 0 < m)
    (w : Fin m → ℚ) (A : Finset (Fin m × Fin (gridSize m))) :
    (packing p P hm w A).value=ExecTerminal.opened w P (grid_pos hm) A ∧
    (packing p P hm w A).ticks ≤ packLimit m n := by
  obtain ⟨he,hc⟩ := TerminalMeter.opened_spec w P (grid_pos hm) A
  have hD : gridSize m ≤ RunBudget.gridCap m (PrepParams.inverse m) := Complexity.grid_polynomial .. 
  exact ⟨he,hc.trans (budget_mono m n hD)⟩


end UFL.PipelineMeter
