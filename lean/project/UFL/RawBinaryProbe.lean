import UFL.RawRoundCost
import UFL.InputEnvelope
import UFL.RationalTreeCost

/-! One actual binary score evaluation at an arbitrary reachable comparison, including
    a losing alternative. Score-tree construction and earlier state transitions have
    their own costs. The count here includes binary arithmetic and copying its operands. -/
namespace UFL.RawBinaryProbe
open UFL.PolynomialEnvelope UFL.UniformBudget UFL.InputEnvelope UFL.DensePipeline
open UFL.ExecPipeline UFL.Complexity UFL.NumericSchedule UFL.RationalRun
open UFL.PhysicalOperands UFL.ScoreOperands UFL.RationalTreeCost

def maximumSlots : Form := polyRunBitBudgetTotalSlots .facilities (polyPrepParamsInverse .facilities)
def operations : Form := polyStepCountsScoreCost maximumSlots .customers maximumSlots
def height : Form := roundWidth .facilities .customers .bits
def cost : Form := operations*rational (height+1)+(2*operations+1)*(8*(height+2))

def FastScore (H limit : ℕ) {N J : ℕ} (p : Controller.Data N J)
    (z : Option (Fin N)) (v : DeRand.Vector N) : Prop :=
  let e := objectiveTree p z v
  ∃ hh : All H e, (execute H e hh).value=(p.source z).value v ∧
    (execute H e hh).cells+visits e*(8*(H+2)) ≤ limit

theorem from_operands {N J M H : ℕ} (p : Controller.Data N J)
    (z : Option (Fin N)) (v : DeRand.Vector N) (hN : N ≤ M) (hh : All H (objectiveTree p z v)) :
    let c := StepCounts.scoreCost M J M
    FastScore H (c*RationalWork.allowance (H+1)+(2*c+1)*(8*(H+2))) p z v := by
  let e := objectiveTree p z v
  have he : eval e=StepCounts.stage (p.baseFee z) p.fees (p.rows z) v := stage_tree_eval _ _ _ _
  have hs := RunCounts.score_measure p z v
  have hm : StepCounts.scoreCost N J N ≤ StepCounts.scoreCost M J M := by
    unfold StepCounts.scoreCost; gcongr
  have hc := ((congrArg StepCounts.Measured.ops he).le.trans hs.2).trans hm
  refine ⟨hh,(execute H e hh).correct.trans ((congrArg StepCounts.Measured.value he).trans hs.1),?_⟩
  apply (tree_charge H e hh).trans
  gcongr

theorem reachable {m n : ℕ} (t : Table m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) (k : ℕ) (hk : k ∈ ScaleGrid.candidates (m+1)) (r : ℕ)
    (hr : r+1 ≤ rounds m (PrepParams.inverse m)) :
    let p := t.problem
    let U := PrepParams.inverse m
    let T := rounds m U
    let P := prepare p v hv hm hn
    let D := grid m U
    let b := DenseSize.size t
    let w := fun i => ScaleGrid.factor (m+1) k*p.fee i
    let g : ℚ := 1/(D:ℚ)
    let s : ℚ := 1/(stepDen m U:ℚ)
    let state := RunCache.runCached p.d w P.R g s (degree U T) T (start P.A P.S P.R) r
    let data := RunCache.cachedData state (RunCache.pairTable p.d) p.d w P.R g s (degree U T) r T
    ∀ (z : Option (Fin state.active.card)) (ks : List (Fin state.active.card)) (i : Fin state.active.card) (a : Bool),
      let G := (data.source z).value
      FastScore (height.eval m n b) (cost.weight*(b+1)^cost.degree) data z
        (DeRand.setAt (DeRand.greedyBy G ks (data.remaining z)) i (DeRand.bitVal a)) := by
  intro p U T P D b w g s state data z ks i a G
  let x := DeRand.setAt (DeRand.greedyBy G ks (data.remaining z)) i (DeRand.bitVal a)
  have hcap : state.active.card ≤ maximumSlots.eval m n b :=
    (RunCounts.active_cap state).trans (Nat.mul_le_mul_left m (grid_polynomial m U))
  have hh := all_mono (InputEnvelope.round_bound m n b) (objectiveTree data z x)
    (RawRoundCost.operands t v hv hm hn k hk r hr z ks i a)
  have hw := from_operands data z x hcap hh
  obtain ⟨proof,correct,usage⟩ := hw
  obtain ⟨hd,hj,_,_⟩ := DenseSize.covers t (Or.inr hm)
  exact ⟨proof,correct,usage.trans (bounded cost m n b b hd hj le_rfl)⟩

#print axioms reachable
end UFL.RawBinaryProbe
