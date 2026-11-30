import UFL.ControllerTape
import UFL.RawRoundCost
import UFL.InputEnvelope

namespace UFL.ControllerReachable
open UFL.ControllerFields UFL.ControllerTape UFL.RationalRun UFL.RunHeights
open UFL.ScoreBits UFL.RunCache UFL.ExecPipeline UFL.DensePipeline UFL.NumericSchedule
open UFL.Complexity hiding Fits
open UFL.PolynomialEnvelope UFL.UniformBudget
variable {m n : ℕ}

def fieldWidth (m b : ℕ) :=
  let U := PrepParams.inverse m
  fieldBits U (rounds m U) (RawRoundCost.width m b) (m*grid m U)

theorem width_le (m n b : ℕ) : fieldWidth m b ≤ InputEnvelope.scheduledWidth m n b := by
  let u := fieldWidth m b
  let M := m*grid m (PrepParams.inverse m)
  change u ≤ (2*StepCounts.scoreCost M n M+1)*(2*u+2)
  calc u ≤ 2*u+2 := by omega
       _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)

def budget : Form :=
  let m := Form.facilities
  let n := Form.customers
  let N := polyRunBitBudgetTotalSlots m (polyPrepParamsInverse m)
  let M := 4+(N+(n*N+(n*N+(3*n+N*N))))
  let W := 2*(InputEnvelope.roundWidth m n .bits+1)+1
  M*(3*M+3)+1+(4*(M*(W+1))+2*W+1)

theorem price (m n b : ℕ) {N : ℕ} (h : N ≤ m*grid m (PrepParams.inverse m)) :
    unit (slots N n) (fieldWidth m b) ≤ budget.eval m n b := by
  let M := RunBitBudget.totalSlots m (PrepParams.inverse m)
  have hn : N ≤ M := h.trans (Nat.mul_le_mul_left _ (grid_polynomial ..))
  have hm : slots N n ≤ slots M n := by unfold slots; gcongr
  have hw := (width_le m n b).trans (InputEnvelope.round_bound m n b)
  change unit (slots N n) (fieldWidth m b) ≤ unit (slots M n) ((InputEnvelope.roundWidth _ _ _).eval m n b)
  dsimp only [unit]; gcongr

/-- Every sequence of typed field queries at any reachable comparison has a
    physical binary-tape replay with polynomial overhead per query. -/
theorem at_round (t : Table m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) (k : ℕ) (hk : k∈ScaleGrid.candidates (m+1)) (r : ℕ)
    (hr : r+1 ≤ rounds m (PrepParams.inverse m)) :
    let b := DenseSize.size t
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
    let u := fieldWidth m b
    ∀ ks : List (Key state.active.card n),
      let out := ControllerTape.read data u ks
      out.answers.map (RationalStorage.decodeField (u+1)) =
        ks.map (fun x ↦ ((field data x).num,(field data x).den)) ∧
      out.ticks ≤ ks.length*(budget.weight*(b+1)^budget.degree) := by
  intro b U T D p P w g s state data u ks
  obtain ⟨hd,hw,hR,hg,hs⟩ := RawRoundCost.inputs t v hv hm hn k hk
  have caps (j : Fin n) : Fits (state.cap j) (3+RawRoundCost.width m b) := by
    dsimp only [state]; rw [run_cached_eq]
    exact start_run_caps P.A P.S p.d w P.R g s (degree U T) T _ r hR hd j
  have hp : Bounded data u := by
    dsimp only [data]; rw [cached_data_eq]
    exact data_bounded state p.d w P.R g s U T r (RawRoundCost.width m b) hr hg hs hd hw hR caps
  obtain ⟨entries,_,work⟩ := read_many data u hp ks
  obtain ⟨hM,hN,_,_⟩ := DenseSize.covers t (Or.inr hm)
  exact ⟨entries,work.trans (Nat.mul_le_mul_left _ ((price m n b (RunCounts.active_cap state)).trans
    (bounded budget m n b b hM hN le_rfl)))⟩

#print axioms at_round
end UFL.ControllerReachable
