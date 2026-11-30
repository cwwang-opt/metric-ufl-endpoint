import UFL.PolynomialEnvelope
import UFL.RunBudget
import UFL.RunBitBudget
import UFL.PrepParams
import UFL.RegretEnergy

namespace UFL.UniformBudget
open PolynomialEnvelope

def polyComplexityScale (m u : Form) : Form := 100 * m * u

@[simp] theorem eval_polyComplexityScale (m₀ n₀ b₀ : ℕ) (m u : Form) :
    (polyComplexityScale m u).eval m₀ n₀ b₀ = Complexity.scale (m.eval m₀ n₀ b₀) (u.eval m₀ n₀ b₀) := by rfl

def polyComplexitySideBound (m u : Form) : Form := 64 * (polyComplexityScale m u + 1)

@[simp] theorem eval_polyComplexitySideBound (m₀ n₀ b₀ : ℕ) (m u : Form) :
    (polyComplexitySideBound m u).eval m₀ n₀ b₀ = Complexity.sideBound (m.eval m₀ n₀ b₀) (u.eval m₀ n₀ b₀) := by rfl

def polyComplexityHorizonBound (m u : Form) : Form := 4 * (polyComplexityScale m u + 5)

@[simp] theorem eval_polyComplexityHorizonBound (m₀ n₀ b₀ : ℕ) (m u : Form) :
    (polyComplexityHorizonBound m u).eval m₀ n₀ b₀ = Complexity.horizonBound (m.eval m₀ n₀ b₀) (u.eval m₀ n₀ b₀) := by rfl

def polyComplexityStepBound (m u : Form) : Form := 100 * u * (m + 2) * (polyComplexityHorizonBound m u + 1)

@[simp] theorem eval_polyComplexityStepBound (m₀ n₀ b₀ : ℕ) (m u : Form) :
    (polyComplexityStepBound m u).eval m₀ n₀ b₀ = Complexity.stepBound (m.eval m₀ n₀ b₀) (u.eval m₀ n₀ b₀) := by rfl

def polyComplexityRoundBound (m u : Form) : Form := polyComplexityHorizonBound m u * polyComplexityStepBound m u

@[simp] theorem eval_polyComplexityRoundBound (m₀ n₀ b₀ : ℕ) (m u : Form) :
    (polyComplexityRoundBound m u).eval m₀ n₀ b₀ = Complexity.roundBound (m.eval m₀ n₀ b₀) (u.eval m₀ n₀ b₀) := by rfl

def polyPrepParamsInverse (m : Form) : Form := 10000*(m+1)

@[simp] theorem eval_polyPrepParamsInverse (m₀ n₀ b₀ : ℕ) (m : Form) :
    (polyPrepParamsInverse m).eval m₀ n₀ b₀ = PrepParams.inverse (m.eval m₀ n₀ b₀) := by rfl

def polyNumericScheduleDegree (U T : Form) : Form := 1000000*U*(T+1)^2

@[simp] theorem eval_polyNumericScheduleDegree (m₀ n₀ b₀ : ℕ) (U T : Form) :
    (polyNumericScheduleDegree U T).eval m₀ n₀ b₀ = NumericSchedule.degree (U.eval m₀ n₀ b₀) (T.eval m₀ n₀ b₀) := by rfl

def polyTaperHeightBreakBits (N b : Form) : Form := N*(b+1)+2*b+2

@[simp] theorem eval_polyTaperHeightBreakBits (m₀ n₀ b₀ : ℕ) (N b : Form) :
    (polyTaperHeightBreakBits N b).eval m₀ n₀ b₀ = TaperHeight.breakBits (N.eval m₀ n₀ b₀) (b.eval m₀ n₀ b₀) := by rfl

def polyTaperHeightCandidateBits (N b : Form) : Form := polyTaperHeightBreakBits N b + N*(b+1) + N*(2*b+1) + b+1

@[simp] theorem eval_polyTaperHeightCandidateBits (m₀ n₀ b₀ : ℕ) (N b : Form) :
    (polyTaperHeightCandidateBits N b).eval m₀ n₀ b₀ = TaperHeight.candidateBits (N.eval m₀ n₀ b₀) (b.eval m₀ n₀ b₀) := by rfl

def polyTaperHeightMarginalBits (N b : Form) : Form := polyTaperHeightCandidateBits N b + 2*b+1

@[simp] theorem eval_polyTaperHeightMarginalBits (m₀ n₀ b₀ : ℕ) (N b : Form) :
    (polyTaperHeightMarginalBits N b).eval m₀ n₀ b₀ = TaperHeight.marginalBits (N.eval m₀ n₀ b₀) (b.eval m₀ n₀ b₀) := by rfl

def polyClockBitsTermBits (n b : Form) : Form := n*b+n*n+n+2

@[simp] theorem eval_polyClockBitsTermBits (m₀ n₀ b₀ : ℕ) (n b : Form) :
    (polyClockBitsTermBits n b).eval m₀ n₀ b₀ = ClockBits.termBits (n.eval m₀ n₀ b₀) (b.eval m₀ n₀ b₀) := by rfl

def polyClockBitsSeriesBits (n b : Form) : Form := n*(polyClockBitsTermBits n b+1)

@[simp] theorem eval_polyClockBitsSeriesBits (m₀ n₀ b₀ : ℕ) (n b : Form) :
    (polyClockBitsSeriesBits n b).eval m₀ n₀ b₀ = ClockBits.seriesBits (n.eval m₀ n₀ b₀) (b.eval m₀ n₀ b₀) := by rfl

def polyClockBitsCoeffBits (n b : Form) : Form := 2*polyClockBitsSeriesBits n b+b+8

@[simp] theorem eval_polyClockBitsCoeffBits (m₀ n₀ b₀ : ℕ) (n b : Form) :
    (polyClockBitsCoeffBits n b).eval m₀ n₀ b₀ = ClockBits.coeffBits (n.eval m₀ n₀ b₀) (b.eval m₀ n₀ b₀) := by rfl

def polyScoreBitsRowBits (M b : Form) : Form := 5*b+4*(M*(2*b+1))+M*(4*b+2)+5

@[simp] theorem eval_polyScoreBitsRowBits (m₀ n₀ b₀ : ℕ) (M b : Form) :
    (polyScoreBitsRowBits M b).eval m₀ n₀ b₀ = ScoreBits.rowBits (M.eval m₀ n₀ b₀) (b.eval m₀ n₀ b₀) := by rfl

def polyRunHeightsClkBits (U T b : Form) : Form := polyClockBitsCoeffBits (polyNumericScheduleDegree U T) (T*polyClockBitsSeriesBits (polyNumericScheduleDegree U T) b)

@[simp] theorem eval_polyRunHeightsClkBits (m₀ n₀ b₀ : ℕ) (U T b : Form) :
    (polyRunHeightsClkBits U T b).eval m₀ n₀ b₀ = RunHeights.clkBits (U.eval m₀ n₀ b₀) (T.eval m₀ n₀ b₀) (b.eval m₀ n₀ b₀) := by rfl

def polyRunHeightsInitialBits (U T b M : Form) : Form := 2*polyRunHeightsClkBits U T b+2*b+M+T*(b+1)+10

@[simp] theorem eval_polyRunHeightsInitialBits (m₀ n₀ b₀ : ℕ) (U T b M : Form) :
    (polyRunHeightsInitialBits U T b M).eval m₀ n₀ b₀ = RunHeights.initialBits (U.eval m₀ n₀ b₀) (T.eval m₀ n₀ b₀) (b.eval m₀ n₀ b₀) (M.eval m₀ n₀ b₀) := by rfl

def polyRunHeightsFieldBits (U T b M : Form) : Form := polyRunHeightsInitialBits U T b M + polyTaperHeightMarginalBits M (polyRunHeightsInitialBits U T b M)+1

@[simp] theorem eval_polyRunHeightsFieldBits (m₀ n₀ b₀ : ℕ) (U T b M : Form) :
    (polyRunHeightsFieldBits U T b M).eval m₀ n₀ b₀ = RunHeights.fieldBits (U.eval m₀ n₀ b₀) (T.eval m₀ n₀ b₀) (b.eval m₀ n₀ b₀) (M.eval m₀ n₀ b₀) := by rfl

def polyRunHeightsScoreBits (M J u : Form) : Form := 
  let b := 2*u+1
  b + M*(2*b+1)+1 + J*(polyScoreBitsRowBits M b+1)+1

@[simp] theorem eval_polyRunHeightsScoreBits (m₀ n₀ b₀ : ℕ) (M J u : Form) :
    (polyRunHeightsScoreBits M J u).eval m₀ n₀ b₀ = RunHeights.scoreBits (M.eval m₀ n₀ b₀) (J.eval m₀ n₀ b₀) (u.eval m₀ n₀ b₀) := by rfl

def polyRunBitBudgetGridUpper (m U : Form) : Form := polyComplexitySideBound m U*polyComplexitySideBound m U

@[simp] theorem eval_polyRunBitBudgetGridUpper (m₀ n₀ b₀ : ℕ) (m U : Form) :
    (polyRunBitBudgetGridUpper m U).eval m₀ n₀ b₀ = RunBitBudget.gridUpper (m.eval m₀ n₀ b₀) (U.eval m₀ n₀ b₀) := by rfl

def polyRunBitBudgetTotalSlots (m U : Form) : Form := m*polyRunBitBudgetGridUpper m U

@[simp] theorem eval_polyRunBitBudgetTotalSlots (m₀ n₀ b₀ : ℕ) (m U : Form) :
    (polyRunBitBudgetTotalSlots m U).eval m₀ n₀ b₀ = RunBitBudget.totalSlots (m.eval m₀ n₀ b₀) (U.eval m₀ n₀ b₀) := by rfl

def polyRunBitBudgetRawBits (m U b : Form) : Form := b+polyRunBitBudgetGridUpper m U+polyComplexityStepBound m U+1

@[simp] theorem eval_polyRunBitBudgetRawBits (m₀ n₀ b₀ : ℕ) (m U b : Form) :
    (polyRunBitBudgetRawBits m U b).eval m₀ n₀ b₀ = RunBitBudget.rawBits (m.eval m₀ n₀ b₀) (U.eval m₀ n₀ b₀) (b.eval m₀ n₀ b₀) := by rfl

def polyRunBitBudgetMaximumHeight (m J U b : Form) : Form := 
  let M := polyRunBitBudgetTotalSlots m U
  let u := polyRunHeightsFieldBits U (polyComplexityRoundBound m U) (polyRunBitBudgetRawBits m U b) M
  polyRunHeightsScoreBits M J u

@[simp] theorem eval_polyRunBitBudgetMaximumHeight (m₀ n₀ b₀ : ℕ) (m J U b : Form) :
    (polyRunBitBudgetMaximumHeight m J U b).eval m₀ n₀ b₀ = RunBitBudget.maximumHeight (m.eval m₀ n₀ b₀) (J.eval m₀ n₀ b₀) (U.eval m₀ n₀ b₀) (b.eval m₀ n₀ b₀) := by rfl

def polyStepCountsScoreCost (F J M : Form) : Form := 2*F+J*(13*M+10)+2

@[simp] theorem eval_polyStepCountsScoreCost (m₀ n₀ b₀ : ℕ) (F J M : Form) :
    (polyStepCountsScoreCost F J M).eval m₀ n₀ b₀ = StepCounts.scoreCost (F.eval m₀ n₀ b₀) (J.eval m₀ n₀ b₀) (M.eval m₀ n₀ b₀) := by rfl

def polyTaperScanScanCost (N : Form) : Form := 
  let H := 2*N+2
  (5*N+1) + H^2*(16*N+5) + (H+H^2)*(7*N+3)

@[simp] theorem eval_polyTaperScanScanCost (m₀ n₀ b₀ : ℕ) (N : Form) :
    (polyTaperScanScanCost N).eval m₀ n₀ b₀ = TaperScan.scanCost (N.eval m₀ n₀ b₀) := by rfl

def polyRunBudgetSortAllowance (N : Form) : Form := N*N+3

@[simp] theorem eval_polyRunBudgetSortAllowance (m₀ n₀ b₀ : ℕ) (N : Form) :
    (polyRunBudgetSortAllowance N).eval m₀ n₀ b₀ = RunBudget.sortAllowance (N.eval m₀ n₀ b₀) := by rfl

def polyRunBudgetTableAllowance (N J : Form) : Form := N*N+J*N+6*N+8*J+2

@[simp] theorem eval_polyRunBudgetTableAllowance (m₀ n₀ b₀ : ℕ) (N J : Form) :
    (polyRunBudgetTableAllowance N J).eval m₀ n₀ b₀ = RunBudget.tableAllowance (N.eval m₀ n₀ b₀) (J.eval m₀ n₀ b₀) := by rfl

def polyRunBudgetScoreAllowance (N J : Form) : Form := 4*polyStepCountsScoreCost N J N + 16*(J+1)*(N+1)^2+10

@[simp] theorem eval_polyRunBudgetScoreAllowance (m₀ n₀ b₀ : ℕ) (N J : Form) :
    (polyRunBudgetScoreAllowance N J).eval m₀ n₀ b₀ = RunBudget.scoreAllowance (N.eval m₀ n₀ b₀) (J.eval m₀ n₀ b₀) := by rfl

def polyRunBudgetSetupAllowance (N J Δ n T : Form) : Form := 
  18*(n+3)^2+6*(T+1)+N*polyTaperScanScanCost N+
    20*(J+1)*(N+Δ+2)^3 + 8*(polyRunBudgetSortAllowance N)*(N+1)^2+polyRunBudgetTableAllowance N J

@[simp] theorem eval_polyRunBudgetSetupAllowance (m₀ n₀ b₀ : ℕ) (N J Δ n T : Form) :
    (polyRunBudgetSetupAllowance N J Δ n T).eval m₀ n₀ b₀ = RunBudget.setupAllowance (N.eval m₀ n₀ b₀) (J.eval m₀ n₀ b₀) (Δ.eval m₀ n₀ b₀) (n.eval m₀ n₀ b₀) (T.eval m₀ n₀ b₀) := by rfl

def polyRunBudgetRoundBoundOps (M J Δ n T : Form) : Form := 
  polyRunBudgetSetupAllowance M J Δ n T+4*M*polyRunBudgetScoreAllowance M J+8*(J+1)*(M+1)*(M+1)

@[simp] theorem eval_polyRunBudgetRoundBoundOps (m₀ n₀ b₀ : ℕ) (M J Δ n T : Form) :
    (polyRunBudgetRoundBoundOps M J Δ n T).eval m₀ n₀ b₀ = RunBudget.roundBoundOps (M.eval m₀ n₀ b₀) (J.eval m₀ n₀ b₀) (Δ.eval m₀ n₀ b₀) (n.eval m₀ n₀ b₀) (T.eval m₀ n₀ b₀) := by rfl

def polyRunBudgetGridCap (m U : Form) : Form := polyComplexitySideBound m U*polyComplexitySideBound m U

@[simp] theorem eval_polyRunBudgetGridCap (m₀ n₀ b₀ : ℕ) (m U : Form) :
    (polyRunBudgetGridCap m U).eval m₀ n₀ b₀ = RunBudget.gridCap (m.eval m₀ n₀ b₀) (U.eval m₀ n₀ b₀) := by rfl

def polyRunBudgetScheduleWork (m J U : Form) : Form := 
  let G := polyRunBudgetGridCap m U
  let T := polyComplexityRoundBound m U
  T*polyRunBudgetRoundBoundOps (m*G) J G (polyNumericScheduleDegree U T) T

@[simp] theorem eval_polyRunBudgetScheduleWork (m₀ n₀ b₀ : ℕ) (m J U : Form) :
    (polyRunBudgetScheduleWork m J U).eval m₀ n₀ b₀ = RunBudget.scheduleWork (m.eval m₀ n₀ b₀) (J.eval m₀ n₀ b₀) (U.eval m₀ n₀ b₀) := by rfl

def polyRunBudgetStartupAllowance (m J : Form) : Form := (m+1)^2*(8*(J+1)^2+5)+4*J+4

@[simp] theorem eval_polyRunBudgetStartupAllowance (m₀ n₀ b₀ : ℕ) (m J : Form) :
    (polyRunBudgetStartupAllowance m J).eval m₀ n₀ b₀ = RunBudget.startupAllowance (m.eval m₀ n₀ b₀) (J.eval m₀ n₀ b₀) := by rfl

def polyRegretScale (m n : Form) : Form := 10000*(m+1)*(n+1)

@[simp] theorem eval_polyRegretScale (m₀ n₀ b₀ : ℕ) (m n : Form) :
    (polyRegretScale m n).eval m₀ n₀ b₀ = Regret.scale (m.eval m₀ n₀ b₀) (n.eval m₀ n₀ b₀) := by rfl

def polyRegretCharge (m n : Form) : Form := (m*n+1)*polyRegretScale m n

@[simp] theorem eval_polyRegretCharge (m₀ n₀ b₀ : ℕ) (m n : Form) :
    (polyRegretCharge m n).eval m₀ n₀ b₀ = Regret.charge (m.eval m₀ n₀ b₀) (n.eval m₀ n₀ b₀) := by rfl

def polyRegretPrecision (m n : Form) : Form := (m+1)*polyRegretScale m n

@[simp] theorem eval_polyRegretPrecision (m₀ n₀ b₀ : ℕ) (m n : Form) :
    (polyRegretPrecision m n).eval m₀ n₀ b₀ = Regret.precision (m.eval m₀ n₀ b₀) (n.eval m₀ n₀ b₀) := by rfl

def polyRegretCap (m n : Form) : Form := (m*n+1+2*polyRegretCharge m n)*polyRegretPrecision m n

@[simp] theorem eval_polyRegretCap (m₀ n₀ b₀ : ℕ) (m n : Form) :
    (polyRegretCap m n).eval m₀ n₀ b₀ = Regret.cap (m.eval m₀ n₀ b₀) (n.eval m₀ n₀ b₀) := by rfl

def polyRegretHorizon (m n : Form) : Form := polyRegretCap m n*polyRegretPrecision m n

@[simp] theorem eval_polyRegretHorizon (m₀ n₀ b₀ : ℕ) (m n : Form) :
    (polyRegretHorizon m n).eval m₀ n₀ b₀ = Regret.horizon (m.eval m₀ n₀ b₀) (n.eval m₀ n₀ b₀) := by rfl

/-- The full schedule arithmetic, the reachable score height and the number of input-solver
iterations have uniform polynomial envelopes in a single explicit size parameter. -/
theorem uniform : ∃ C k : ℕ, ∀ m n b size : ℕ, m ≤ size → n ≤ size → b ≤ size →
    (RunBudget.startupAllowance m n+RunBudget.scheduleWork m n (PrepParams.inverse m)) +
      RunBitBudget.maximumHeight m n (PrepParams.inverse m) b + Regret.horizon m n ≤ C*(size+1)^k := by
  let m' := Form.facilities
  let n' := Form.customers
  let b' := Form.bits
  let U := polyPrepParamsInverse m'
  let p := (polyRunBudgetStartupAllowance m' n'+polyRunBudgetScheduleWork m' n' U)+
    polyRunBitBudgetMaximumHeight m' n' U b'+polyRegretHorizon m' n'
  refine ⟨p.weight,p.degree,?_⟩
  intro m n b size hm hn hb
  exact bounded p m n b size hm hn hb

end UFL.UniformBudget
