import UFL.BinaryCircuit
namespace UFL.BinaryInterpret
open UFL.CostCircuit UFL.BinaryCircuit UFL.PolynomialEnvelope
variable {fac cust input : ℕ}
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
local instance {R : Type} [Algebra R] (k : ℕ) : OfNat R k := ⟨Algebra.literal k⟩
local instance {R : Type} [Algebra R] : Add R := ⟨Algebra.plus⟩
local instance {R : Type} [Algebra R] : Mul R := ⟨Algebra.times⟩
local instance {R : Type} [Algebra R] : Pow R ℕ := ⟨Algebra.power⟩
abbrev E := Estimate fac cust input
private theorem value_add (x y : @E fac cust input) : (x+y).value=x.value+y.value := rfl
private theorem value_mul (x y : @E fac cust input) : (x*y).value=x.value*y.value := rfl
private theorem value_pow (x : @E fac cust input) (d : ℕ) : (x^d).value=x.value^d := rfl
private theorem value_lit (d : ℕ) : (@OfNat.ofNat (@E fac cust input) d _).value = @OfNat.ofNat ℕ d _ := rfl
private theorem expression_add (x y : @E fac cust input) : (x+y).expression=x.expression+y.expression := rfl
private theorem expression_mul (x y : @E fac cust input) : (x*y).expression=x.expression*y.expression := rfl
private theorem expression_pow (x : @E fac cust input) (d : ℕ) : (x^d).expression=x.expression^d := rfl
private theorem expression_lit (d : ℕ) : (@OfNat.ofNat (@E fac cust input) d _).expression = @OfNat.ofNat Form d _ := rfl


theorem binaryWorkPassCost_value (w : Estimate fac cust input) :
    (binaryWorkPassCost w).value = binaryWorkPassCost w.value := by
  simp only [binaryWorkPassCost,value_add,value_mul,value_pow,value_lit] <;> rfl

theorem binaryWorkPassCost_expression (w : Estimate fac cust input) :
    (binaryWorkPassCost w).expression = binaryWorkPassCost w.expression := by
  simp only [binaryWorkPassCost,expression_add,expression_mul,expression_pow,expression_lit] <;> rfl

theorem binaryWorkPairCost_value (w : Estimate fac cust input) :
    (binaryWorkPairCost w).value = binaryWorkPairCost w.value := by
  simp only [binaryWorkPairCost,value_add,value_mul,value_pow,value_lit,binaryWorkPassCost_value] <;> rfl

theorem binaryWorkPairCost_expression (w : Estimate fac cust input) :
    (binaryWorkPairCost w).expression = binaryWorkPairCost w.expression := by
  simp only [binaryWorkPairCost,expression_add,expression_mul,expression_pow,expression_lit,binaryWorkPassCost_expression] <;> rfl

theorem binaryNormalizeAllowance_value (w : Estimate fac cust input) :
    (binaryNormalizeAllowance w).value = binaryNormalizeAllowance w.value := by
  simp only [binaryNormalizeAllowance,value_add,value_mul,value_pow,value_lit,binaryWorkPassCost_value,binaryWorkPairCost_value] <;> rfl

theorem binaryNormalizeAllowance_expression (w : Estimate fac cust input) :
    (binaryNormalizeAllowance w).expression = binaryNormalizeAllowance w.expression := by
  simp only [binaryNormalizeAllowance,expression_add,expression_mul,expression_pow,expression_lit,binaryWorkPassCost_expression,binaryWorkPairCost_expression] <;> rfl

theorem rationalWorkAllowance_value (w : Estimate fac cust input) :
    (rationalWorkAllowance w).value = rationalWorkAllowance w.value := by
  simp only [rationalWorkAllowance,value_add,value_mul,value_pow,value_lit,binaryNormalizeAllowance_value] <;> rfl

theorem rationalWorkAllowance_expression (w : Estimate fac cust input) :
    (rationalWorkAllowance w).expression = rationalWorkAllowance w.expression := by
  simp only [rationalWorkAllowance,expression_add,expression_mul,expression_pow,expression_lit,binaryNormalizeAllowance_expression] <;> rfl

theorem numericScheduleDegree_value (U T : Estimate fac cust input) :
    (numericScheduleDegree U T).value = numericScheduleDegree U.value T.value := by
  simp only [numericScheduleDegree,value_add,value_mul,value_pow,value_lit] <;> rfl

theorem numericScheduleDegree_expression (U T : Estimate fac cust input) :
    (numericScheduleDegree U T).expression = numericScheduleDegree U.expression T.expression := by
  simp only [numericScheduleDegree,expression_add,expression_mul,expression_pow,expression_lit] <;> rfl

theorem clockBitsTermBits_value (n b : Estimate fac cust input) :
    (clockBitsTermBits n b).value = clockBitsTermBits n.value b.value := by
  simp only [clockBitsTermBits,value_add,value_mul,value_pow,value_lit] <;> rfl

theorem clockBitsTermBits_expression (n b : Estimate fac cust input) :
    (clockBitsTermBits n b).expression = clockBitsTermBits n.expression b.expression := by
  simp only [clockBitsTermBits,expression_add,expression_mul,expression_pow,expression_lit] <;> rfl

theorem clockBitsSeriesBits_value (n b : Estimate fac cust input) :
    (clockBitsSeriesBits n b).value = clockBitsSeriesBits n.value b.value := by
  simp only [clockBitsSeriesBits,value_add,value_mul,value_pow,value_lit,clockBitsTermBits_value] <;> rfl

theorem clockBitsSeriesBits_expression (n b : Estimate fac cust input) :
    (clockBitsSeriesBits n b).expression = clockBitsSeriesBits n.expression b.expression := by
  simp only [clockBitsSeriesBits,expression_add,expression_mul,expression_pow,expression_lit,clockBitsTermBits_expression] <;> rfl

theorem clockBitsCoeffBits_value (n b : Estimate fac cust input) :
    (clockBitsCoeffBits n b).value = clockBitsCoeffBits n.value b.value := by
  simp only [clockBitsCoeffBits,value_add,value_mul,value_pow,value_lit,clockBitsSeriesBits_value] <;> rfl

theorem clockBitsCoeffBits_expression (n b : Estimate fac cust input) :
    (clockBitsCoeffBits n b).expression = clockBitsCoeffBits n.expression b.expression := by
  simp only [clockBitsCoeffBits,expression_add,expression_mul,expression_pow,expression_lit,clockBitsSeriesBits_expression] <;> rfl

theorem taperHeightBreakBits_value (N b : Estimate fac cust input) :
    (taperHeightBreakBits N b).value = taperHeightBreakBits N.value b.value := by
  simp only [taperHeightBreakBits,value_add,value_mul,value_pow,value_lit] <;> rfl

theorem taperHeightBreakBits_expression (N b : Estimate fac cust input) :
    (taperHeightBreakBits N b).expression = taperHeightBreakBits N.expression b.expression := by
  simp only [taperHeightBreakBits,expression_add,expression_mul,expression_pow,expression_lit] <;> rfl

theorem taperHeightCandidateBits_value (N b : Estimate fac cust input) :
    (taperHeightCandidateBits N b).value = taperHeightCandidateBits N.value b.value := by
  simp only [taperHeightCandidateBits,value_add,value_mul,value_pow,value_lit,taperHeightBreakBits_value] <;> rfl

theorem taperHeightCandidateBits_expression (N b : Estimate fac cust input) :
    (taperHeightCandidateBits N b).expression = taperHeightCandidateBits N.expression b.expression := by
  simp only [taperHeightCandidateBits,expression_add,expression_mul,expression_pow,expression_lit,taperHeightBreakBits_expression] <;> rfl

theorem taperHeightMarginalBits_value (N b : Estimate fac cust input) :
    (taperHeightMarginalBits N b).value = taperHeightMarginalBits N.value b.value := by
  simp only [taperHeightMarginalBits,value_add,value_mul,value_pow,value_lit,taperHeightCandidateBits_value] <;> rfl

theorem taperHeightMarginalBits_expression (N b : Estimate fac cust input) :
    (taperHeightMarginalBits N b).expression = taperHeightMarginalBits N.expression b.expression := by
  simp only [taperHeightMarginalBits,expression_add,expression_mul,expression_pow,expression_lit,taperHeightCandidateBits_expression] <;> rfl

theorem scoreBitsRowBits_value (M b : Estimate fac cust input) :
    (scoreBitsRowBits M b).value = scoreBitsRowBits M.value b.value := by
  simp only [scoreBitsRowBits,value_add,value_mul,value_pow,value_lit] <;> rfl

theorem scoreBitsRowBits_expression (M b : Estimate fac cust input) :
    (scoreBitsRowBits M b).expression = scoreBitsRowBits M.expression b.expression := by
  simp only [scoreBitsRowBits,expression_add,expression_mul,expression_pow,expression_lit] <;> rfl

theorem runHeightsClkBits_value (U T b : Estimate fac cust input) :
    (runHeightsClkBits U T b).value = runHeightsClkBits U.value T.value b.value := by
  simp only [runHeightsClkBits,value_add,value_mul,value_pow,value_lit,numericScheduleDegree_value,clockBitsSeriesBits_value,clockBitsCoeffBits_value] <;> rfl

theorem runHeightsClkBits_expression (U T b : Estimate fac cust input) :
    (runHeightsClkBits U T b).expression = runHeightsClkBits U.expression T.expression b.expression := by
  simp only [runHeightsClkBits,expression_add,expression_mul,expression_pow,expression_lit,numericScheduleDegree_expression,clockBitsSeriesBits_expression,clockBitsCoeffBits_expression] <;> rfl

theorem runHeightsInitialBits_value (U T b M : Estimate fac cust input) :
    (runHeightsInitialBits U T b M).value = runHeightsInitialBits U.value T.value b.value M.value := by
  simp only [runHeightsInitialBits,value_add,value_mul,value_pow,value_lit,runHeightsClkBits_value] <;> rfl

theorem runHeightsInitialBits_expression (U T b M : Estimate fac cust input) :
    (runHeightsInitialBits U T b M).expression = runHeightsInitialBits U.expression T.expression b.expression M.expression := by
  simp only [runHeightsInitialBits,expression_add,expression_mul,expression_pow,expression_lit,runHeightsClkBits_expression] <;> rfl

theorem runHeightsFieldBits_value (U T b M : Estimate fac cust input) :
    (runHeightsFieldBits U T b M).value = runHeightsFieldBits U.value T.value b.value M.value := by
  simp only [runHeightsFieldBits,value_add,value_mul,value_pow,value_lit,taperHeightMarginalBits_value,runHeightsInitialBits_value] <;> rfl

theorem runHeightsFieldBits_expression (U T b M : Estimate fac cust input) :
    (runHeightsFieldBits U T b M).expression = runHeightsFieldBits U.expression T.expression b.expression M.expression := by
  simp only [runHeightsFieldBits,expression_add,expression_mul,expression_pow,expression_lit,taperHeightMarginalBits_expression,runHeightsInitialBits_expression] <;> rfl

theorem runHeightsScoreBits_value (M J u : Estimate fac cust input) :
    (runHeightsScoreBits M J u).value = runHeightsScoreBits M.value J.value u.value := by
  simp only [runHeightsScoreBits,value_add,value_mul,value_pow,value_lit,scoreBitsRowBits_value] <;> rfl

theorem runHeightsScoreBits_expression (M J u : Estimate fac cust input) :
    (runHeightsScoreBits M J u).expression = runHeightsScoreBits M.expression J.expression u.expression := by
  simp only [runHeightsScoreBits,expression_add,expression_mul,expression_pow,expression_lit,scoreBitsRowBits_expression] <;> rfl

theorem stepCountsScoreCost_value (F J M : Estimate fac cust input) :
    (stepCountsScoreCost F J M).value = stepCountsScoreCost F.value J.value M.value := by
  simp only [stepCountsScoreCost,value_add,value_mul,value_pow,value_lit] <;> rfl

theorem stepCountsScoreCost_expression (F J M : Estimate fac cust input) :
    (stepCountsScoreCost F J M).expression = stepCountsScoreCost F.expression J.expression M.expression := by
  simp only [stepCountsScoreCost,expression_add,expression_mul,expression_pow,expression_lit] <;> rfl

theorem physicalOperandsObjectiveWidth_value (N J u : Estimate fac cust input) :
    (physicalOperandsObjectiveWidth N J u).value = physicalOperandsObjectiveWidth N.value J.value u.value := by
  simp only [physicalOperandsObjectiveWidth,value_add,value_mul,value_pow,value_lit,stepCountsScoreCost_value] <;> rfl

theorem physicalOperandsObjectiveWidth_expression (N J u : Estimate fac cust input) :
    (physicalOperandsObjectiveWidth N J u).expression = physicalOperandsObjectiveWidth N.expression J.expression u.expression := by
  simp only [physicalOperandsObjectiveWidth,expression_add,expression_mul,expression_pow,expression_lit,stepCountsScoreCost_expression] <;> rfl

theorem scalarProgramPerGate_value (H : Estimate fac cust input) :
    (scalarProgramPerGate H).value = scalarProgramPerGate H.value := by
  simp only [scalarProgramPerGate,value_add,value_mul,value_pow,value_lit,rationalWorkAllowance_value] <;> rfl

theorem scalarProgramPerGate_expression (H : Estimate fac cust input) :
    (scalarProgramPerGate H).expression = scalarProgramPerGate H.expression := by
  simp only [scalarProgramPerGate,expression_add,expression_mul,expression_pow,expression_lit,rationalWorkAllowance_expression] <;> rfl

theorem rationalSetupCostLeafAllowance_value (u : Estimate fac cust input) :
    (rationalSetupCostLeafAllowance u).value = rationalSetupCostLeafAllowance u.value := by
  simp only [rationalSetupCostLeafAllowance,value_add,value_mul,value_pow,value_lit,rationalWorkAllowance_value] <;> rfl

theorem rationalSetupCostLeafAllowance_expression (u : Estimate fac cust input) :
    (rationalSetupCostLeafAllowance u).expression = rationalSetupCostLeafAllowance u.expression := by
  simp only [rationalSetupCostLeafAllowance,expression_add,expression_mul,expression_pow,expression_lit,rationalWorkAllowance_expression] <;> rfl

theorem compiledClockLengthBound_value (n r : Estimate fac cust input) :
    (compiledClockLengthBound n r).value = compiledClockLengthBound n.value r.value := by
  simp only [compiledClockLengthBound,value_add,value_mul,value_pow,value_lit] <;> rfl

theorem compiledClockLengthBound_expression (n r : Estimate fac cust input) :
    (compiledClockLengthBound n r).expression = compiledClockLengthBound n.expression r.expression := by
  simp only [compiledClockLengthBound,expression_add,expression_mul,expression_pow,expression_lit] <;> rfl

theorem compiledTaperKnotCount_value (N : Estimate fac cust input) :
    (compiledTaperKnotCount N).value = compiledTaperKnotCount N.value := by
  simp only [compiledTaperKnotCount,value_add,value_mul,value_pow,value_lit] <;> rfl

theorem compiledTaperKnotCount_expression (N : Estimate fac cust input) :
    (compiledTaperKnotCount N).expression = compiledTaperKnotCount N.expression := by
  simp only [compiledTaperKnotCount,expression_add,expression_mul,expression_pow,expression_lit] <;> rfl

theorem compiledTaperKnotWidth_value (N : Estimate fac cust input) :
    (compiledTaperKnotWidth N).value = compiledTaperKnotWidth N.value := by
  simp only [compiledTaperKnotWidth,value_add,value_mul,value_pow,value_lit] <;> rfl

theorem compiledTaperKnotWidth_expression (N : Estimate fac cust input) :
    (compiledTaperKnotWidth N).expression = compiledTaperKnotWidth N.expression := by
  simp only [compiledTaperKnotWidth,expression_add,expression_mul,expression_pow,expression_lit] <;> rfl

theorem compiledTaperRootWidth_value (N : Estimate fac cust input) :
    (compiledTaperRootWidth N).value = compiledTaperRootWidth N.value := by
  simp only [compiledTaperRootWidth,value_add,value_mul,value_pow,value_lit,compiledTaperKnotWidth_value] <;> rfl

theorem compiledTaperRootWidth_expression (N : Estimate fac cust input) :
    (compiledTaperRootWidth N).expression = compiledTaperRootWidth N.expression := by
  simp only [compiledTaperRootWidth,expression_add,expression_mul,expression_pow,expression_lit,compiledTaperKnotWidth_expression] <;> rfl

theorem compiledTaperTrialWidth_value (N : Estimate fac cust input) :
    (compiledTaperTrialWidth N).value = compiledTaperTrialWidth N.value := by
  simp only [compiledTaperTrialWidth,value_add,value_mul,value_pow,value_lit,compiledTaperKnotWidth_value,compiledTaperRootWidth_value] <;> rfl

theorem compiledTaperTrialWidth_expression (N : Estimate fac cust input) :
    (compiledTaperTrialWidth N).expression = compiledTaperTrialWidth N.expression := by
  simp only [compiledTaperTrialWidth,expression_add,expression_mul,expression_pow,expression_lit,compiledTaperKnotWidth_expression,compiledTaperRootWidth_expression] <;> rfl

theorem compiledTaperMassWidth_value (N : Estimate fac cust input) :
    (compiledTaperMassWidth N).value = compiledTaperMassWidth N.value := by
  simp only [compiledTaperMassWidth,value_add,value_mul,value_pow,value_lit,compiledTaperTrialWidth_value] <;> rfl

theorem compiledTaperMassWidth_expression (N : Estimate fac cust input) :
    (compiledTaperMassWidth N).expression = compiledTaperMassWidth N.expression := by
  simp only [compiledTaperMassWidth,expression_add,expression_mul,expression_pow,expression_lit,compiledTaperTrialWidth_expression] <;> rfl

theorem compiledTaperTestedWidth_value (N : Estimate fac cust input) :
    (compiledTaperTestedWidth N).value = compiledTaperTestedWidth N.value := by
  simp only [compiledTaperTestedWidth,value_add,value_mul,value_pow,value_lit,compiledTaperTrialWidth_value,compiledTaperMassWidth_value] <;> rfl

theorem compiledTaperTestedWidth_expression (N : Estimate fac cust input) :
    (compiledTaperTestedWidth N).expression = compiledTaperTestedWidth N.expression := by
  simp only [compiledTaperTestedWidth,expression_add,expression_mul,expression_pow,expression_lit,compiledTaperTrialWidth_expression,compiledTaperMassWidth_expression] <;> rfl

theorem compiledTaperLengthBound_value (N : Estimate fac cust input) :
    (compiledTaperLengthBound N).value = compiledTaperLengthBound N.value := by
  simp only [compiledTaperLengthBound,value_add,value_mul,value_pow,value_lit,compiledTaperKnotCount_value,compiledTaperTestedWidth_value] <;> rfl

theorem compiledTaperLengthBound_expression (N : Estimate fac cust input) :
    (compiledTaperLengthBound N).expression = compiledTaperLengthBound N.expression := by
  simp only [compiledTaperLengthBound,expression_add,expression_mul,expression_pow,expression_lit,compiledTaperKnotCount_expression,compiledTaperTestedWidth_expression] <;> rfl

theorem compiledColumnLengthBound_value (N : Estimate fac cust input) :
    (compiledColumnLengthBound N).value = compiledColumnLengthBound N.value := by
  simp only [compiledColumnLengthBound,value_add,value_mul,value_pow,value_lit,compiledTaperLengthBound_value] <;> rfl

theorem compiledColumnLengthBound_expression (N : Estimate fac cust input) :
    (compiledColumnLengthBound N).expression = compiledColumnLengthBound N.expression := by
  simp only [compiledColumnLengthBound,expression_add,expression_mul,expression_pow,expression_lit,compiledTaperLengthBound_expression] <;> rfl

theorem clockBundleInputWidth_value (n T M b : Estimate fac cust input) :
    (clockBundleInputWidth n T M b).value = clockBundleInputWidth n.value T.value M.value b.value := by
  simp only [clockBundleInputWidth,value_add,value_mul,value_pow,value_lit,clockBitsSeriesBits_value,clockBitsCoeffBits_value] <;> rfl

theorem clockBundleInputWidth_expression (n T M b : Estimate fac cust input) :
    (clockBundleInputWidth n T M b).expression = clockBundleInputWidth n.expression T.expression M.expression b.expression := by
  simp only [clockBundleInputWidth,expression_add,expression_mul,expression_pow,expression_lit,clockBitsSeriesBits_expression,clockBitsCoeffBits_expression] <;> rfl

theorem clockBundleCallBudget_value (n T u : Estimate fac cust input) :
    (clockBundleCallBudget n T u).value = clockBundleCallBudget n.value T.value u.value := by
  simp only [clockBundleCallBudget,value_add,value_mul,value_pow,value_lit,scalarProgramPerGate_value,compiledClockLengthBound_value] <;> rfl

theorem clockBundleCallBudget_expression (n T u : Estimate fac cust input) :
    (clockBundleCallBudget n T u).expression = clockBundleCallBudget n.expression T.expression u.expression := by
  simp only [clockBundleCallBudget,expression_add,expression_mul,expression_pow,expression_lit,scalarProgramPerGate_expression,compiledClockLengthBound_expression] <;> rfl

theorem physicalColumnBinaryBudget_value (M u : Estimate fac cust input) :
    (physicalColumnBinaryBudget M u).value = physicalColumnBinaryBudget M.value u.value := by
  simp only [physicalColumnBinaryBudget,value_add,value_mul,value_pow,value_lit,rationalWorkAllowance_value,scalarProgramPerGate_value,compiledColumnLengthBound_value] <;> rfl

theorem physicalColumnBinaryBudget_expression (M u : Estimate fac cust input) :
    (physicalColumnBinaryBudget M u).expression = physicalColumnBinaryBudget M.expression u.expression := by
  simp only [physicalColumnBinaryBudget,expression_add,expression_mul,expression_pow,expression_lit,rationalWorkAllowance_expression,scalarProgramPerGate_expression,compiledColumnLengthBound_expression] <;> rfl

theorem physicalColumnVisitBudget_value (M : Estimate fac cust input) :
    (physicalColumnVisitBudget M).value = physicalColumnVisitBudget M.value := by
  simp only [physicalColumnVisitBudget,value_add,value_mul,value_pow,value_lit] <;> rfl

theorem physicalColumnVisitBudget_expression (M : Estimate fac cust input) :
    (physicalColumnVisitBudget M).expression = physicalColumnVisitBudget M.expression := by
  simp only [physicalColumnVisitBudget,expression_add,expression_mul,expression_pow,expression_lit] <;> rfl

theorem phaseSupplierSmallFee_value (u : Estimate fac cust input) :
    (phaseSupplierSmallFee u).value = phaseSupplierSmallFee u.value := by
  simp only [phaseSupplierSmallFee,value_add,value_mul,value_pow,value_lit,rationalWorkAllowance_value] <;> rfl

theorem phaseSupplierSmallFee_expression (u : Estimate fac cust input) :
    (phaseSupplierSmallFee u).expression = phaseSupplierSmallFee u.expression := by
  simp only [phaseSupplierSmallFee,expression_add,expression_mul,expression_pow,expression_lit,rationalWorkAllowance_expression] <;> rfl

theorem phaseSupplierBinaryBudget_value (M J n T b : Estimate fac cust input) :
    (phaseSupplierBinaryBudget M J n T b).value = phaseSupplierBinaryBudget M.value J.value n.value T.value b.value := by
  simp only [phaseSupplierBinaryBudget,value_add,value_mul,value_pow,value_lit,clockBundleInputWidth_value,clockBundleCallBudget_value,physicalColumnBinaryBudget_value,phaseSupplierSmallFee_value] <;> rfl

theorem phaseSupplierBinaryBudget_expression (M J n T b : Estimate fac cust input) :
    (phaseSupplierBinaryBudget M J n T b).expression = phaseSupplierBinaryBudget M.expression J.expression n.expression T.expression b.expression := by
  simp only [phaseSupplierBinaryBudget,expression_add,expression_mul,expression_pow,expression_lit,clockBundleInputWidth_expression,clockBundleCallBudget_expression,physicalColumnBinaryBudget_expression,phaseSupplierSmallFee_expression] <;> rfl

theorem phaseSupplierVisitBudget_value (M J : Estimate fac cust input) :
    (phaseSupplierVisitBudget M J).value = phaseSupplierVisitBudget M.value J.value := by
  simp only [phaseSupplierVisitBudget,value_add,value_mul,value_pow,value_lit,physicalColumnVisitBudget_value] <;> rfl

theorem phaseSupplierVisitBudget_expression (M J : Estimate fac cust input) :
    (phaseSupplierVisitBudget M J).expression = phaseSupplierVisitBudget M.expression J.expression := by
  simp only [phaseSupplierVisitBudget,expression_add,expression_mul,expression_pow,expression_lit,physicalColumnVisitBudget_expression] <;> rfl

theorem binaryAdvanceGuardBudget_value (u : Estimate fac cust input) :
    (binaryAdvanceGuardBudget u).value = binaryAdvanceGuardBudget u.value := by
  simp only [binaryAdvanceGuardBudget,value_add,value_mul,value_pow,value_lit,rationalWorkAllowance_value] <;> rfl

theorem binaryAdvanceGuardBudget_expression (u : Estimate fac cust input) :
    (binaryAdvanceGuardBudget u).expression = binaryAdvanceGuardBudget u.expression := by
  simp only [binaryAdvanceGuardBudget,expression_add,expression_mul,expression_pow,expression_lit,rationalWorkAllowance_expression] <;> rfl

theorem binaryChooserPrepBudget_value (N J u : Estimate fac cust input) :
    (binaryChooserPrepBudget N J u).value = binaryChooserPrepBudget N.value J.value u.value := by
  simp only [binaryChooserPrepBudget,value_add,value_mul,value_pow,value_lit,rationalWorkAllowance_value,rationalSetupCostLeafAllowance_value] <;> rfl

theorem binaryChooserPrepBudget_expression (N J u : Estimate fac cust input) :
    (binaryChooserPrepBudget N J u).expression = binaryChooserPrepBudget N.expression J.expression u.expression := by
  simp only [binaryChooserPrepBudget,expression_add,expression_mul,expression_pow,expression_lit,rationalWorkAllowance_expression,rationalSetupCostLeafAllowance_expression] <;> rfl

theorem binaryChooserScoreBudget_value (N J M u : Estimate fac cust input) :
    (binaryChooserScoreBudget N J M u).value = binaryChooserScoreBudget N.value J.value M.value u.value := by
  simp only [binaryChooserScoreBudget,value_add,value_mul,value_pow,value_lit,rationalWorkAllowance_value,stepCountsScoreCost_value,physicalOperandsObjectiveWidth_value,binaryChooserPrepBudget_value] <;> rfl

theorem binaryChooserScoreBudget_expression (N J M u : Estimate fac cust input) :
    (binaryChooserScoreBudget N J M u).expression = binaryChooserScoreBudget N.expression J.expression M.expression u.expression := by
  simp only [binaryChooserScoreBudget,expression_add,expression_mul,expression_pow,expression_lit,rationalWorkAllowance_expression,stepCountsScoreCost_expression,physicalOperandsObjectiveWidth_expression,binaryChooserPrepBudget_expression] <;> rfl

theorem binaryChooserWeightBudget_value (N u : Estimate fac cust input) :
    (binaryChooserWeightBudget N u).value = binaryChooserWeightBudget N.value u.value := by
  simp only [binaryChooserWeightBudget,value_add,value_mul,value_pow,value_lit,rationalWorkAllowance_value] <;> rfl

theorem binaryChooserWeightBudget_expression (N u : Estimate fac cust input) :
    (binaryChooserWeightBudget N u).expression = binaryChooserWeightBudget N.expression u.expression := by
  simp only [binaryChooserWeightBudget,expression_add,expression_mul,expression_pow,expression_lit,rationalWorkAllowance_expression] <;> rfl

theorem binaryChooserVectorBudget_value (N u : Estimate fac cust input) :
    (binaryChooserVectorBudget N u).value = binaryChooserVectorBudget N.value u.value := by
  simp only [binaryChooserVectorBudget,value_add,value_mul,value_pow,value_lit,rationalWorkAllowance_value] <;> rfl

theorem binaryChooserVectorBudget_expression (N u : Estimate fac cust input) :
    (binaryChooserVectorBudget N u).expression = binaryChooserVectorBudget N.expression u.expression := by
  simp only [binaryChooserVectorBudget,expression_add,expression_mul,expression_pow,expression_lit,rationalWorkAllowance_expression] <;> rfl

theorem binaryChooserWidth_value (M J u : Estimate fac cust input) :
    (binaryChooserWidth M J u).value = binaryChooserWidth M.value J.value u.value := by
  simp only [binaryChooserWidth,value_add,value_mul,value_pow,value_lit,runHeightsScoreBits_value] <;> rfl

theorem binaryChooserWidth_expression (M J u : Estimate fac cust input) :
    (binaryChooserWidth M J u).expression = binaryChooserWidth M.expression J.expression u.expression := by
  simp only [binaryChooserWidth,expression_add,expression_mul,expression_pow,expression_lit,runHeightsScoreBits_expression] <;> rfl

theorem binaryChooserPivotBudget_value (N J M u : Estimate fac cust input) :
    (binaryChooserPivotBudget N J M u).value = binaryChooserPivotBudget N.value J.value M.value u.value := by
  simp only [binaryChooserPivotBudget,value_add,value_mul,value_pow,value_lit,rationalWorkAllowance_value,binaryChooserScoreBudget_value,binaryChooserWeightBudget_value,binaryChooserVectorBudget_value,binaryChooserWidth_value] <;> rfl

theorem binaryChooserPivotBudget_expression (N J M u : Estimate fac cust input) :
    (binaryChooserPivotBudget N J M u).expression = binaryChooserPivotBudget N.expression J.expression M.expression u.expression := by
  simp only [binaryChooserPivotBudget,expression_add,expression_mul,expression_pow,expression_lit,rationalWorkAllowance_expression,binaryChooserScoreBudget_expression,binaryChooserWeightBudget_expression,binaryChooserVectorBudget_expression,binaryChooserWidth_expression] <;> rfl

theorem binaryChooserBitBudget_value (N J M u : Estimate fac cust input) :
    (binaryChooserBitBudget N J M u).value = binaryChooserBitBudget N.value J.value M.value u.value := by
  simp only [binaryChooserBitBudget,value_add,value_mul,value_pow,value_lit,rationalWorkAllowance_value,binaryChooserScoreBudget_value,binaryChooserWidth_value] <;> rfl

theorem binaryChooserBitBudget_expression (N J M u : Estimate fac cust input) :
    (binaryChooserBitBudget N J M u).expression = binaryChooserBitBudget N.expression J.expression M.expression u.expression := by
  simp only [binaryChooserBitBudget,expression_add,expression_mul,expression_pow,expression_lit,rationalWorkAllowance_expression,binaryChooserScoreBudget_expression,binaryChooserWidth_expression] <;> rfl

theorem binaryChooserChoiceBudget_value (N J M u : Estimate fac cust input) :
    (binaryChooserChoiceBudget N J M u).value = binaryChooserChoiceBudget N.value J.value M.value u.value := by
  simp only [binaryChooserChoiceBudget,value_add,value_mul,value_pow,value_lit,binaryChooserVectorBudget_value,binaryChooserPivotBudget_value,binaryChooserBitBudget_value] <;> rfl

theorem binaryChooserChoiceBudget_expression (N J M u : Estimate fac cust input) :
    (binaryChooserChoiceBudget N J M u).expression = binaryChooserChoiceBudget N.expression J.expression M.expression u.expression := by
  simp only [binaryChooserChoiceBudget,expression_add,expression_mul,expression_pow,expression_lit,binaryChooserVectorBudget_expression,binaryChooserPivotBudget_expression,binaryChooserBitBudget_expression] <;> rfl

theorem binaryRoundingStageBits_value (M J u : Estimate fac cust input) :
    (binaryRoundingStageBits M J u).value = binaryRoundingStageBits M.value J.value u.value := by
  simp only [binaryRoundingStageBits,value_add,value_mul,value_pow,value_lit,rationalWorkAllowance_value,binaryAdvanceGuardBudget_value,binaryChooserChoiceBudget_value] <;> rfl

theorem binaryRoundingStageBits_expression (M J u : Estimate fac cust input) :
    (binaryRoundingStageBits M J u).expression = binaryRoundingStageBits M.expression J.expression u.expression := by
  simp only [binaryRoundingStageBits,expression_add,expression_mul,expression_pow,expression_lit,rationalWorkAllowance_expression,binaryAdvanceGuardBudget_expression,binaryChooserChoiceBudget_expression] <;> rfl

theorem binaryRoundingStageVisits_value (M J Δ : Estimate fac cust input) :
    (binaryRoundingStageVisits M J Δ).value = binaryRoundingStageVisits M.value J.value Δ.value := by
  simp only [binaryRoundingStageVisits,value_add,value_mul,value_pow,value_lit] <;> rfl

theorem binaryRoundingStageVisits_expression (M J Δ : Estimate fac cust input) :
    (binaryRoundingStageVisits M J Δ).expression = binaryRoundingStageVisits M.expression J.expression Δ.expression := by
  simp only [binaryRoundingStageVisits,expression_add,expression_mul,expression_pow,expression_lit] <;> rfl

theorem realizedRoundingMetricFee_value (m J b : Estimate fac cust input) :
    (realizedRoundingMetricFee m J b).value = realizedRoundingMetricFee m.value J.value b.value := by
  simp only [realizedRoundingMetricFee,value_add,value_mul,value_pow,value_lit,scalarProgramPerGate_value] <;> rfl

theorem realizedRoundingMetricFee_expression (m J b : Estimate fac cust input) :
    (realizedRoundingMetricFee m J b).expression = realizedRoundingMetricFee m.expression J.expression b.expression := by
  simp only [realizedRoundingMetricFee,expression_add,expression_mul,expression_pow,expression_lit,scalarProgramPerGate_expression] <;> rfl

theorem realizedRoundingBinaryBudget_value (m J Δ U T b : Estimate fac cust input) :
    (realizedRoundingBinaryBudget m J Δ U T b).value = realizedRoundingBinaryBudget m.value J.value Δ.value U.value T.value b.value := by
  simp only [realizedRoundingBinaryBudget,value_add,value_mul,value_pow,value_lit,rationalWorkAllowance_value,numericScheduleDegree_value,runHeightsFieldBits_value,phaseSupplierBinaryBudget_value,binaryRoundingStageBits_value,realizedRoundingMetricFee_value] <;> rfl

theorem realizedRoundingBinaryBudget_expression (m J Δ U T b : Estimate fac cust input) :
    (realizedRoundingBinaryBudget m J Δ U T b).expression = realizedRoundingBinaryBudget m.expression J.expression Δ.expression U.expression T.expression b.expression := by
  simp only [realizedRoundingBinaryBudget,expression_add,expression_mul,expression_pow,expression_lit,rationalWorkAllowance_expression,numericScheduleDegree_expression,runHeightsFieldBits_expression,phaseSupplierBinaryBudget_expression,binaryRoundingStageBits_expression,realizedRoundingMetricFee_expression] <;> rfl

theorem realizedRoundingVisitBudget_value (m J Δ T : Estimate fac cust input) :
    (realizedRoundingVisitBudget m J Δ T).value = realizedRoundingVisitBudget m.value J.value Δ.value T.value := by
  simp only [realizedRoundingVisitBudget,value_add,value_mul,value_pow,value_lit,phaseSupplierVisitBudget_value,binaryRoundingStageVisits_value] <;> rfl

theorem realizedRoundingVisitBudget_expression (m J Δ T : Estimate fac cust input) :
    (realizedRoundingVisitBudget m J Δ T).expression = realizedRoundingVisitBudget m.expression J.expression Δ.expression T.expression := by
  simp only [realizedRoundingVisitBudget,expression_add,expression_mul,expression_pow,expression_lit,phaseSupplierVisitBudget_expression,binaryRoundingStageVisits_expression] <;> rfl

end UFL.BinaryInterpret
