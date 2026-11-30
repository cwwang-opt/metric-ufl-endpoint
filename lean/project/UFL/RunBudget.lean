import UFL.RunCache
import UFL.RunHeights
import UFL.PrepParams

/-! A charged execution of the tabulated rational loop. `Footprint` counts
    scored calls and materialized dimensions, and upper-bounds difficult
    subroutines by their certified per-call budgets. It is not a VM-step cost.
    Every transition computes the answer from its actual measured chooser. -/

namespace UFL.RunBudget

open Finset UFL.Controller UFL.RationalRun UFL.RunCache UFL.RunCounts UFL.RunHeights
open UFL.StepCounts UFL.ScoreBits UFL.RatHeight UFL.Complexity UFL.NumericSchedule

structure Footprint where
  stages : ℕ
  columns : ℕ
  scores : ℕ
  tables : ℕ
  sorts : ℕ
  trials : ℕ
  arithmetic : ℕ
  deriving Repr

def null : Footprint := ⟨0,0,0,0,0,0,0⟩
def plus (x y : Footprint) : Footprint :=
  ⟨x.stages+y.stages,x.columns+y.columns,x.scores+y.scores,x.tables+y.tables,
   x.sorts+y.sorts,x.trials+y.trials,x.arithmetic+y.arithmetic⟩

/-- Include repeated construction of a source for `Data.score`. Charge one
    extra subtraction per residual vector read when the bit is not yet fixed. -/
def scoreAllowance (N J : ℕ) := 4*scoreCost N J N + 16*(J+1)*(N+1)^2+10

/-- N-by-N marginals, customer/track/retain/fee arrays, indices, final bit
    vector and new customer caps/track sets. Nested-array headers are counted. -/
def tableAllowance (N J : ℕ) := N*N+J*N+6*N+8*J+2

/-- Three `sortedIndex` constructions per round, and, conservatively, one
    zero-selection sort per lookup in a colocated target column. -/
def sortAllowance (N : ℕ) := N*N+3
def trialAllowance (N : ℕ) := N*((2*N+2)+(2*N+2)^2)

/-- Bounds array/Finset preparation, including row building and ID tests.
    The separate score allowance covers each of the measured score queries. -/
def setupAllowance (N J Δ n T : ℕ) :=
  18*(n+3)^2+6*(T+1)+N*UFL.TaperScan.scanCost N+
    20*(J+1)*(N+Δ+2)^3 + 8*(sortAllowance N)*(N+1)^2+tableAllowance N J

def stepFootprint (N J Δ n T calls rawLimit : ℕ) : Footprint :=
  ⟨1,N,calls,tableAllowance N J,sortAllowance N,trialAllowance N,
    setupAllowance N J Δ n T + calls*scoreAllowance N J + 8*(J+1)*(N+1)*(rawLimit+1)⟩

def roundBoundOps (M J Δ n T : ℕ) :=
  setupAllowance M J Δ n T+4*M*scoreAllowance M J+8*(J+1)*(M+1)*(M+1)

private theorem scan_le (n m : ℕ) (h : n ≤ m) : UFL.TaperScan.scanCost n ≤ UFL.TaperScan.scanCost m := by
  change 5*n+1+(2*n+2)^2*(16*n+5)+((2*n+2)+(2*n+2)^2)*(7*n+3) ≤
    5*m+1+(2*m+2)^2*(16*m+5)+((2*m+2)+(2*m+2)^2)*(7*m+3)
  gcongr

theorem allowance_mono {N M J Δ n T : ℕ} (h : N ≤ M) :
    setupAllowance N J Δ n T ≤ setupAllowance M J Δ n T ∧ scoreAllowance N J ≤ scoreAllowance M J := by
  constructor
  · have hs := scan_le N M h
    unfold setupAllowance sortAllowance tableAllowance; gcongr
  · unfold scoreAllowance scoreCost; gcongr

theorem step_arithmetic (t : State m J Δ) (p : Data t.active.card J) (n T : ℕ) :
    (stepFootprint t.active.card J Δ n T (measuredChoice p).2 (m*Δ)).arithmetic ≤
      roundBoundOps (m*Δ) J Δ n T := by
  have h := allowance_mono (J:=J) (Δ:=Δ) (n:=n) (T:=T) (active_cap t)
  apply Nat.add_le_add (Nat.add_le_add h.1 (Nat.mul_le_mul (active_score_calls t p) h.2))
  have hn := active_cap t
  gcongr

theorem merge_split_bound (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a*a+b*b+(a+b) ≤ (a+b)*(a+b) := by
  have h₁ : a ≤ a*b := by simpa using Nat.mul_le_mul_left a hb
  have h₂ : b ≤ a*b := by simpa using Nat.mul_le_mul_right b ha
  nlinarith only [h₁,h₂]

def execute (D : Fin m → Fin m → ℚ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ)
    (R : Fin J → ℚ) (g s : ℚ) (n T : ℕ) (init : State m J Δ) : ℕ → Frozen m J Δ × Footprint
  | 0 => (freeze init,null)
  | r+1 =>
    let prev := execute D d w R g s n T init r
    let t := prev.1.view
    let p := cachedData t D d w R g s n r T
    let choice := UFL.ArrayChooser.chooseStored p
    let passed := advanceWith t p choice.view
    (freeze passed,plus prev.2 (stepFootprint t.active.card J Δ n T choice.calls (m*Δ)))

theorem execute_state (D : Fin m → Fin m → ℚ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ)
    (R : Fin J → ℚ) (g s : ℚ) (n T : ℕ) (init : State m J Δ) (r : ℕ) :
    (execute D d w R g s n T init r).1.view = loop D d w R g s n T init r := by
  induction r with
  | zero => exact view_freeze init
  | succ r ih =>
    simp only [execute,loop,view_freeze]
    let f := fun t : State m J Δ ↦ let p := cachedData t D d w R g s n r T; advanceWith t p p.choose
    change advanceWith _ _ (UFL.ArrayChooser.chooseStored _).view = _
    rw [(UFL.ArrayChooser.choose_spec _).1]
    exact congrArg f ih

theorem original_state (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n T : ℕ) (init : State m J Δ) (r : ℕ) :
    (execute (pairTable d) d w R g s n T init r).1.view = run d w R g s n T init r :=
  (execute_state _ _ _ _ _ _ _ _ _ _).trans ((frozen_eq _ _ _ _ _ _ _ _ _ _).symm.trans
    (run_cached_eq _ _ _ _ _ _ _ _ _))

theorem execution_bound (D : Fin m → Fin m → ℚ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ)
    (R : Fin J → ℚ) (g s : ℚ) (n T : ℕ) (init : State m J Δ) (r : ℕ) :
    let e := (execute D d w R g s n T init r).2
    e.stages=r ∧ e.columns≤r*(m*Δ) ∧ e.scores≤r*(4*(m*Δ)) ∧
      e.tables≤r*tableAllowance (m*Δ) J ∧ e.sorts≤r*sortAllowance (m*Δ) ∧
      e.trials≤r*trialAllowance (m*Δ) ∧ e.arithmetic≤r*roundBoundOps (m*Δ) J Δ n T := by
  induction r with
  | zero => simp [execute,null]
  | succ r ih =>
    let prev := execute D d w R g s n T init r
    let t := prev.1.view
    let p := cachedData t D d w R g s n r T
    have ha := active_cap t
    have hq := active_score_calls t p
    have hb := step_arithmetic t p n T
    have ht : tableAllowance t.active.card J ≤ tableAllowance (m*Δ) J := by unfold tableAllowance; gcongr
    have hs : sortAllowance t.active.card ≤ sortAllowance (m*Δ) := by unfold sortAllowance; gcongr
    have hv : trialAllowance t.active.card ≤ trialAllowance (m*Δ) := by unfold trialAllowance; gcongr
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := ih
    simp only [execute,plus,stepFootprint,Nat.add_mul,Nat.one_mul,(UFL.ArrayChooser.choose_spec _).2]
    exact ⟨congrArg (·+1) h₁,Nat.add_le_add h₂ ha,Nat.add_le_add h₃ hq,
      Nat.add_le_add h₄ ht,Nat.add_le_add h₅ hs,Nat.add_le_add h₆ hv,Nat.add_le_add h₇ hb⟩

def gridCap (m U : ℕ) := sideBound m U*sideBound m U
def scheduleWork (m J U : ℕ) :=
  let G := gridCap m U
  let T := UFL.Complexity.roundBound m U
  T*roundBoundOps (m*G) J G (degree U T) T

theorem scheduled_work (m J U : ℕ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (init : State m J (grid m U)) :
    let T := rounds m U
    let e := execute (pairTable d) d w R (1/(grid m U:ℚ)) (1/(stepDen m U:ℚ)) (degree U T) T init T
    e.2.arithmetic ≤ scheduleWork m J U := by
  let T := rounds m U
  have h := (execution_bound (pairTable d) d w R (1/(grid m U:ℚ)) (1/(stepDen m U:ℚ))
    (degree U T) T init T).2.2.2.2.2.2
  apply h.trans
  have hT := rounds_polynomial m U
  have hD : grid m U ≤ gridCap m U := grid_polynomial m U
  change rounds m U * roundBoundOps (m*grid m U) J (grid m U) (degree U (rounds m U)) (rounds m U) ≤
    roundBound m U * roundBoundOps (m*gridCap m U) J (gridCap m U) (degree U (roundBound m U)) (roundBound m U)
  have hs := scan_le (m*grid m U) (m*gridCap m U) (Nat.mul_le_mul_left m hD)
  unfold roundBoundOps setupAllowance sortAllowance tableAllowance scoreAllowance scoreCost degree
  gcongr

/-- The initial complete pair table has m² entries, each a max of J absolute
    differences. The per-round charge starts after this once-only construction. -/
theorem pair_table_cells (m J : ℕ) (d : Fin J → Fin m → ℚ) :
    (Array.ofFn (fun a : Fin m ↦ Array.ofFn (fun c : Fin m ↦ UFL.MetricFeatures.pairDistance d a c))).size=m ∧
    ∀ a : Fin m, (Array.ofFn (fun c : Fin m ↦ UFL.MetricFeatures.pairDistance d a c)).size=m := by simp

def startupAllowance (m J : ℕ) := (m+1)^2*(8*(J+1)^2+5)+4*J+4

theorem charged_total (m J U : ℕ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (init : State m J (grid m U)) :
    let T := rounds m U
    let e := execute (pairTable d) d w R (1/(grid m U:ℚ)) (1/(stepDen m U:ℚ)) (degree U T) T init T
    startupAllowance m J+e.2.arithmetic ≤ startupAllowance m J+scheduleWork m J U :=
  Nat.add_le_add_left (scheduled_work m J U d w R init) _

end UFL.RunBudget
