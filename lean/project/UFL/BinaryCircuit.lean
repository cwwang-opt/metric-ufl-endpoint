import UFL.CostCircuit

namespace UFL.BinaryCircuit
open UFL.CostCircuit
variable {R : Type} [Algebra R]
local instance (k : ℕ) : OfNat R k := ⟨Algebra.literal k⟩
local instance : Add R := ⟨Algebra.plus⟩
local instance : Mul R := ⟨Algebra.times⟩
local instance : Pow R ℕ := ⟨Algebra.power⟩

def binaryWorkPassCost (w : R) : R := 9*(w+1)+8

def binaryWorkPairCost (w : R) : R := 2*w*binaryWorkPassCost w+2*(w+1)

def binaryNormalizeAllowance (w : R) : R := w*binaryWorkPairCost w+2*(w*binaryWorkPassCost w)

def rationalWorkAllowance (w : R) : R := binaryNormalizeAllowance (2*w+1)+200*(w+1)^2+32*(w+1)

def numericScheduleDegree (U T : R) : R := 1000000*U*(T+1)^2

def clockBitsTermBits (n b : R) : R := n*b+n*n+n+2

def clockBitsSeriesBits (n b : R) : R := n*(clockBitsTermBits n b+1)

def clockBitsCoeffBits (n b : R) : R := 2*clockBitsSeriesBits n b+b+8

def taperHeightBreakBits (N b : R) : R := N*(b+1)+2*b+2

def taperHeightCandidateBits (N b : R) : R := taperHeightBreakBits N b + N*(b+1) + N*(2*b+1) + b+1

def taperHeightMarginalBits (N b : R) : R := taperHeightCandidateBits N b + 2*b+1

def scoreBitsRowBits (M b : R) : R := 5*b+4*(M*(2*b+1))+M*(4*b+2)+5

def runHeightsClkBits (U T b : R) : R := clockBitsCoeffBits (numericScheduleDegree U T) (T*clockBitsSeriesBits (numericScheduleDegree U T) b)

def runHeightsInitialBits (U T b M : R) : R := 2*runHeightsClkBits U T b+2*b+M+T*(b+1)+10

def runHeightsFieldBits (U T b M : R) : R := runHeightsInitialBits U T b M + taperHeightMarginalBits M (runHeightsInitialBits U T b M)+1

def runHeightsScoreBits (M J u : R) : R := 
  let b := 2*u+1
  b + M*(2*b+1)+1 + J*(scoreBitsRowBits M b+1)+1

def stepCountsScoreCost (F J M : R) : R := 2*F+J*(13*M+10)+2

def physicalOperandsObjectiveWidth (N J u : R) : R := (2*stepCountsScoreCost N J N+1)*(2*u+2)

def scalarProgramPerGate (H : R) : R := rationalWorkAllowance (H+1)+rationalWorkAllowance (H+2)+16*(H+3)

def rationalSetupCostLeafAllowance (u : R) : R := 2*rationalWorkAllowance (u+1)+rationalWorkAllowance (2*u+1)

def compiledClockLengthBound (n r : R) : R := 100*(r+1)*(n+1)^2

def compiledTaperKnotCount (N : R) : R := 2*N+2

def compiledTaperKnotWidth (N : R) : R := 5*(N+1)

def compiledTaperRootWidth (N : R) : R := 20+(N+1)*(100*(compiledTaperKnotWidth N+4))

def compiledTaperTrialWidth (N : R) : R := compiledTaperKnotWidth N+compiledTaperRootWidth N

def compiledTaperMassWidth (N : R) : R := 1+N*(compiledTaperTrialWidth N+16)

def compiledTaperTestedWidth (N : R) : R := 2*compiledTaperTrialWidth N+2*compiledTaperMassWidth N+15

def compiledTaperLengthBound (N : R) : R := 1+(compiledTaperKnotCount N+compiledTaperKnotCount N*compiledTaperKnotCount N)*(compiledTaperTestedWidth N+1)

def compiledColumnLengthBound (N : R) : R := compiledTaperLengthBound N + 32*(N+1)+31

def clockBundleInputWidth (n T M b : R) : R := n+M+T*clockBitsSeriesBits n b+clockBitsCoeffBits n (T*clockBitsSeriesBits n b)+T*(b+1)+2*b+20

def clockBundleCallBudget (n T u : R) : R := compiledClockLengthBound n T*scalarProgramPerGate (compiledClockLengthBound n T*(u+1))

def physicalColumnBinaryBudget (M u : R) : R := M*(2*rationalWorkAllowance (u+1))+compiledColumnLengthBound M*scalarProgramPerGate (compiledColumnLengthBound M*(u+1))

def physicalColumnVisitBudget (M : R) : R := M*(M+1)+M^2+3*M+1

def phaseSupplierSmallFee (u : R) : R := 3*rationalWorkAllowance (7*(u+1)+1)

def phaseSupplierBinaryBudget (M J n T b : R) : R := 
  let u := clockBundleInputWidth n T M b
  8*clockBundleCallBudget n T u+J*(2*phaseSupplierSmallFee u)+M*(M*physicalColumnBinaryBudget M u)

def phaseSupplierVisitBudget (M J : R) : R := M*(M*physicalColumnVisitBudget M)+J*(M*M+M*M+M)

def binaryAdvanceGuardBudget (u : R) : R := rationalWorkAllowance (u+1)+rationalWorkAllowance (2*u+1)

def binaryChooserPrepBudget (N J u : R) : R := N*rationalWorkAllowance (u+1)+J*(rationalWorkAllowance (u+1)+N*rationalSetupCostLeafAllowance u)

def binaryChooserScoreBudget (N J M u : R) : R := 2*binaryChooserPrepBudget N J u+stepCountsScoreCost N J N*
  rationalWorkAllowance (physicalOperandsObjectiveWidth M J u+1)

def binaryChooserWeightBudget (N u : R) : R := 3*rationalWorkAllowance (7*(N+u+1)+1)

def binaryChooserVectorBudget (N u : R) : R := N*rationalWorkAllowance (u+1)

def binaryChooserWidth (M J u : R) : R := runHeightsScoreBits M J u+M+2*u+3

def binaryChooserPivotBudget (N J M u : R) : R := 2*(binaryChooserWeightBudget N u+binaryChooserVectorBudget N u+binaryChooserScoreBudget N J M u)+
  3*rationalWorkAllowance (binaryChooserWidth M J u+1)

def binaryChooserBitBudget (N J M u : R) : R := 2*binaryChooserScoreBudget N J M u+5*rationalWorkAllowance (binaryChooserWidth M J u+1)

def binaryChooserChoiceBudget (N J M u : R) : R := N*binaryChooserPivotBudget N J M u+binaryChooserVectorBudget N u+N*binaryChooserBitBudget N J M u

def binaryRoundingStageBits (M J u : R) : R := binaryChooserChoiceBudget M J M u+
  J*(M*binaryAdvanceGuardBudget u+rationalWorkAllowance (u+1))

def binaryRoundingStageVisits (M J Δ : R) : R := (M+Δ)^2+J*M^2

def realizedRoundingMetricFee (m J b : R) : R := m*(m*((8*J+1)*scalarProgramPerGate ((8*J+1)*(b+1))))

def realizedRoundingBinaryBudget (m J Δ U T b : R) : R := 
  let M := m*Δ
  let n := numericScheduleDegree U T
  realizedRoundingMetricFee m J b+J*rationalWorkAllowance (b+3+1)+T*(phaseSupplierBinaryBudget M J n T b+binaryRoundingStageBits M J (runHeightsFieldBits U T b M))

def realizedRoundingVisitBudget (m J Δ T : R) : R := 
  let M := m*Δ
  T*(phaseSupplierVisitBudget M J+binaryRoundingStageVisits M J Δ)

end UFL.BinaryCircuit
