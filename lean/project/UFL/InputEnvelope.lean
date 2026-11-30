import UFL.UniformBudget
import UFL.RegretBudget
import UFL.DenseSize
import UFL.RationalPrimitives
import UFL.PhysicalOperands
import UFL.ScaleGrid

namespace UFL.InputEnvelope
open UFL.PolynomialEnvelope UFL.UniformBudget UFL.DensePipeline

/-- Closed polynomials for the literal binary primitive used on score-tree nodes. -/
def pass (w : Form) := 9*(w+1)+8
def pair (w : Form) := 2*w*pass w+2*(w+1)
def normalize (w : Form) := w*pair w+2*(w*pass w)
def rational (w : Form) := normalize (2*w+1)+200*(w+1)^2+32*(w+1)

theorem rational_eval (w : Form) (m n b : ℕ) :
    (rational w).eval m n b=RationalWork.allowance (w.eval m n b) := rfl

def regret (m n : Form) :=
  let prep := n*(48*m+8)+4
  let step := n*(48*m+12)+m*(8*n+20)+n*(m*24)+4*m+8
  let finish := (m*(4*n+4)+6*(n*m)+3*n+4)+(m*(8*n+8)+6*(n*m)+4)+2*(6*m+n*(6*m+4)+4*n+4)+1
  prep + polyRegretHorizon m n*step + finish

theorem regret_eval (m n b : ℕ) :
    (regret .facilities .customers).eval m n b=Regret.workBudget m n := rfl

def priceWidth (m n b : Form) :=
  let T := polyRegretHorizon m n
  let q := polyRegretCharge m n
  let v := 2*(T+1)
  let B := n*(b+b+1+1)
  let row := (q+1+b)+(B+(T+1))+1
  let site := (q+1+b)+(B+n*(T+2))+1
  let obj := m*(b+v+1)+n*(m*(b+v+1)+1)+1
  B+row+site+v+obj+(2*b+2)+(T+2)

theorem price_bound (m n b : ℕ) :
    Regret.wordBound m n b ≤ (priceWidth .facilities .customers .bits).eval m n b := by
  let T := Regret.horizon m n
  have h : Regret.outputBits m n ≤ 2*(T+1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log2_le_self _) _)
  change _ ≤ Regret.budgetBits n b+Regret.rowBitsBound m n b+Regret.siteBitsBound m n b+
    (2*(T+1))+Regret.objectiveBits m n b (2*(T+1))+(2*b+2)+(T+2)
  unfold Regret.wordBound Regret.objectiveBits
  gcongr

def roundWidth (m n b : Form) :=
  let U := polyPrepParamsInverse m
  let M := polyRunBitBudgetTotalSlots m U
  let T := polyComplexityRoundBound m U
  let scaled := 3*(1000*(m+1))+3*(1000*(m+1))+b
  let fields := polyRunHeightsFieldBits U T (polyRunBitBudgetRawBits m U scaled) M
  (2*polyStepCountsScoreCost M n M+1)*(2*fields+2)

def scheduledWidth (m n b : ℕ) :=
  let U := PrepParams.inverse m
  let D := Complexity.grid m U
  let T := Complexity.rounds m U
  let scaled := 3*ScaleGrid.denom (m+1)+3*ScaleGrid.denom (m+1)+b
  PhysicalOperands.objectiveWidth (m*D) n (RunHeights.fieldBits U T (RunBitBudget.rawBits m U scaled) (m*D))

theorem round_bound (m n b : ℕ) :
    scheduledWidth m n b ≤ (roundWidth .facilities .customers .bits).eval m n b := by
  let U := PrepParams.inverse m
  let M := RunBitBudget.totalSlots m U
  let T := Complexity.roundBound m U
  let bits := RunBitBudget.rawBits m U (3*ScaleGrid.denom (m+1)+3*ScaleGrid.denom (m+1)+b)
  have hD : m*Complexity.grid m U ≤ M := Nat.mul_le_mul_left m (Complexity.grid_polynomial m U)
  have hT : Complexity.rounds m U ≤ T := Complexity.rounds_polynomial m U
  have hf : RunHeights.fieldBits U (Complexity.rounds m U) bits (m*Complexity.grid m U) ≤
      RunHeights.fieldBits U T bits M := by
    unfold RunHeights.fieldBits RunHeights.initialBits RunHeights.clkBits ClockBits.coeffBits
      ClockBits.seriesBits ClockBits.termBits TaperHeight.marginalBits TaperHeight.candidateBits
      TaperHeight.breakBits NumericSchedule.degree
    gcongr
  change PhysicalOperands.objectiveWidth (m*Complexity.grid m U) n _ ≤
    PhysicalOperands.objectiveWidth M n (RunHeights.fieldBits U T bits M)
  unfold PhysicalOperands.objectiveWidth StepCounts.scoreCost
  gcongr

def widths := priceWidth .facilities .customers .bits+roundWidth .facilities .customers .bits+1

theorem uniform : ∃ C k : ℕ, ∀ {m n : ℕ} (t : Table m n) (_ : n = 0 ∨ 0 < m),
    let b := DenseSize.size t
    Regret.workBudget m n+RationalWork.allowance ((widths.eval m n b)+1) ≤ C*(b+1)^k := by
  let total := regret .facilities .customers+rational (widths+1)
  refine ⟨total.weight,total.degree,?_⟩
  intro m n t h
  obtain ⟨hm,hn,_,_⟩ := DenseSize.covers t h
  exact bounded total m n (DenseSize.size t) (DenseSize.size t) hm hn le_rfl

end UFL.InputEnvelope
