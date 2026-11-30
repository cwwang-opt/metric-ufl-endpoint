import UFL.BinaryCircuit
import UFL.RealizedRounding
namespace UFL.BinaryNatural
open UFL.CostCircuit UFL.BinaryCircuit

theorem binaryWorkPassCost_nat (w : ℕ) :
    binaryWorkPassCost w = BinaryWork.passCost w := by
  simp only [binaryWorkPassCost,BinaryWork.passCost] <;> rfl

theorem binaryWorkPairCost_nat (w : ℕ) :
    binaryWorkPairCost w = BinaryWork.pairCost w := by
  simp only [binaryWorkPairCost,BinaryWork.pairCost,binaryWorkPassCost_nat] <;> rfl

theorem binaryNormalizeAllowance_nat (w : ℕ) :
    binaryNormalizeAllowance w = BinaryNormalize.allowance w := by
  simp only [binaryNormalizeAllowance,BinaryNormalize.allowance,binaryWorkPassCost_nat,binaryWorkPairCost_nat] <;> rfl

theorem rationalWorkAllowance_nat (w : ℕ) :
    rationalWorkAllowance w = RationalWork.allowance w := by
  simp only [rationalWorkAllowance,RationalWork.allowance,binaryNormalizeAllowance_nat] <;> rfl

theorem numericScheduleDegree_nat (U T : ℕ) :
    numericScheduleDegree U T = NumericSchedule.degree U T := by
  simp only [numericScheduleDegree,NumericSchedule.degree] <;> rfl

theorem clockBitsTermBits_nat (n b : ℕ) :
    clockBitsTermBits n b = ClockBits.termBits n b := by
  simp only [clockBitsTermBits,ClockBits.termBits] <;> rfl

theorem clockBitsSeriesBits_nat (n b : ℕ) :
    clockBitsSeriesBits n b = ClockBits.seriesBits n b := by
  simp only [clockBitsSeriesBits,ClockBits.seriesBits,clockBitsTermBits_nat] <;> rfl

theorem clockBitsCoeffBits_nat (n b : ℕ) :
    clockBitsCoeffBits n b = ClockBits.coeffBits n b := by
  simp only [clockBitsCoeffBits,ClockBits.coeffBits,clockBitsSeriesBits_nat] <;> rfl

theorem taperHeightBreakBits_nat (N b : ℕ) :
    taperHeightBreakBits N b = TaperHeight.breakBits N b := by
  simp only [taperHeightBreakBits,TaperHeight.breakBits] <;> rfl

theorem taperHeightCandidateBits_nat (N b : ℕ) :
    taperHeightCandidateBits N b = TaperHeight.candidateBits N b := by
  simp only [taperHeightCandidateBits,TaperHeight.candidateBits,taperHeightBreakBits_nat] <;> rfl

theorem taperHeightMarginalBits_nat (N b : ℕ) :
    taperHeightMarginalBits N b = TaperHeight.marginalBits N b := by
  simp only [taperHeightMarginalBits,TaperHeight.marginalBits,taperHeightCandidateBits_nat] <;> rfl

theorem scoreBitsRowBits_nat (M b : ℕ) :
    scoreBitsRowBits M b = ScoreBits.rowBits M b := by
  simp only [scoreBitsRowBits,ScoreBits.rowBits] <;> rfl

theorem runHeightsClkBits_nat (U T b : ℕ) :
    runHeightsClkBits U T b = RunHeights.clkBits U T b := by
  simp only [runHeightsClkBits,RunHeights.clkBits,numericScheduleDegree_nat,clockBitsSeriesBits_nat,clockBitsCoeffBits_nat] <;> rfl

theorem runHeightsInitialBits_nat (U T b M : ℕ) :
    runHeightsInitialBits U T b M = RunHeights.initialBits U T b M := by
  simp only [runHeightsInitialBits,RunHeights.initialBits,runHeightsClkBits_nat] <;> rfl

theorem runHeightsFieldBits_nat (U T b M : ℕ) :
    runHeightsFieldBits U T b M = RunHeights.fieldBits U T b M := by
  simp only [runHeightsFieldBits,RunHeights.fieldBits,taperHeightMarginalBits_nat,runHeightsInitialBits_nat] <;> rfl

theorem runHeightsScoreBits_nat (M J u : ℕ) :
    runHeightsScoreBits M J u = RunHeights.scoreBits M J u := by
  simp only [runHeightsScoreBits,RunHeights.scoreBits,scoreBitsRowBits_nat] <;> rfl

theorem stepCountsScoreCost_nat (F J M : ℕ) :
    stepCountsScoreCost F J M = StepCounts.scoreCost F J M := by
  simp only [stepCountsScoreCost,StepCounts.scoreCost] <;> rfl

theorem physicalOperandsObjectiveWidth_nat (N J u : ℕ) :
    physicalOperandsObjectiveWidth N J u = PhysicalOperands.objectiveWidth N J u := by
  simp only [physicalOperandsObjectiveWidth,PhysicalOperands.objectiveWidth,stepCountsScoreCost_nat] <;> rfl

theorem scalarProgramPerGate_nat (H : ℕ) :
    scalarProgramPerGate H = ScalarProgram.perGate H := by
  simp only [scalarProgramPerGate,ScalarProgram.perGate,rationalWorkAllowance_nat] <;> rfl

theorem rationalSetupCostLeafAllowance_nat (u : ℕ) :
    rationalSetupCostLeafAllowance u = RationalSetupCost.leafAllowance u := by
  simp only [rationalSetupCostLeafAllowance,RationalSetupCost.leafAllowance,rationalWorkAllowance_nat] <;> rfl

theorem compiledClockLengthBound_nat (n r : ℕ) :
    compiledClockLengthBound n r = CompiledClock.lengthBound n r := by
  simp only [compiledClockLengthBound,CompiledClock.lengthBound] <;> rfl

theorem compiledTaperKnotCount_nat (N : ℕ) :
    compiledTaperKnotCount N = CompiledTaper.knotCount N := by
  simp only [compiledTaperKnotCount,CompiledTaper.knotCount] <;> rfl

theorem compiledTaperKnotWidth_nat (N : ℕ) :
    compiledTaperKnotWidth N = CompiledTaper.knotWidth N := by
  simp only [compiledTaperKnotWidth,CompiledTaper.knotWidth] <;> rfl

theorem compiledTaperRootWidth_nat (N : ℕ) :
    compiledTaperRootWidth N = CompiledTaper.rootWidth N := by
  simp only [compiledTaperRootWidth,CompiledTaper.rootWidth,compiledTaperKnotWidth_nat] <;> rfl

theorem compiledTaperTrialWidth_nat (N : ℕ) :
    compiledTaperTrialWidth N = CompiledTaper.trialWidth N := by
  simp only [compiledTaperTrialWidth,CompiledTaper.trialWidth,compiledTaperKnotWidth_nat,compiledTaperRootWidth_nat] <;> rfl

theorem compiledTaperMassWidth_nat (N : ℕ) :
    compiledTaperMassWidth N = CompiledTaper.massWidth N := by
  simp only [compiledTaperMassWidth,CompiledTaper.massWidth,compiledTaperTrialWidth_nat] <;> rfl

theorem compiledTaperTestedWidth_nat (N : ℕ) :
    compiledTaperTestedWidth N = CompiledTaper.testedWidth N := by
  simp only [compiledTaperTestedWidth,CompiledTaper.testedWidth,compiledTaperTrialWidth_nat,compiledTaperMassWidth_nat] <;> rfl

theorem compiledTaperLengthBound_nat (N : ℕ) :
    compiledTaperLengthBound N = CompiledTaper.lengthBound N := by
  simp only [compiledTaperLengthBound,CompiledTaper.lengthBound,compiledTaperKnotCount_nat,compiledTaperTestedWidth_nat] <;> rfl

theorem compiledColumnLengthBound_nat (N : ℕ) :
    compiledColumnLengthBound N = CompiledColumn.lengthBound N := by
  simp only [compiledColumnLengthBound,CompiledColumn.lengthBound,compiledTaperLengthBound_nat] <;> rfl

theorem clockBundleInputWidth_nat (n T M b : ℕ) :
    clockBundleInputWidth n T M b = ClockBundle.inputWidth n T M b := by
  simp only [clockBundleInputWidth,ClockBundle.inputWidth,clockBitsSeriesBits_nat,clockBitsCoeffBits_nat] <;> rfl

theorem clockBundleCallBudget_nat (n T u : ℕ) :
    clockBundleCallBudget n T u = ClockBundle.callBudget n T u := by
  simp only [clockBundleCallBudget,ClockBundle.callBudget,scalarProgramPerGate_nat,compiledClockLengthBound_nat] <;> rfl

theorem physicalColumnBinaryBudget_nat (M u : ℕ) :
    physicalColumnBinaryBudget M u = PhysicalColumn.binaryBudget M u := by
  simp only [physicalColumnBinaryBudget,PhysicalColumn.binaryBudget,rationalWorkAllowance_nat,scalarProgramPerGate_nat,compiledColumnLengthBound_nat] <;> rfl

theorem physicalColumnVisitBudget_nat (M : ℕ) :
    physicalColumnVisitBudget M = PhysicalColumn.visitBudget M := by
  simp only [physicalColumnVisitBudget,PhysicalColumn.visitBudget] <;> rfl

theorem phaseSupplierSmallFee_nat (u : ℕ) :
    phaseSupplierSmallFee u = PhaseSupplier.smallFee u := by
  simp only [phaseSupplierSmallFee,PhaseSupplier.smallFee,rationalWorkAllowance_nat] <;> rfl

theorem phaseSupplierBinaryBudget_nat (M J n T b : ℕ) :
    phaseSupplierBinaryBudget M J n T b = PhaseSupplier.binaryBudget M J n T b := by
  simp only [phaseSupplierBinaryBudget,PhaseSupplier.binaryBudget,clockBundleInputWidth_nat,clockBundleCallBudget_nat,physicalColumnBinaryBudget_nat,phaseSupplierSmallFee_nat] <;> rfl

theorem phaseSupplierVisitBudget_nat (M J : ℕ) :
    phaseSupplierVisitBudget M J = PhaseSupplier.visitBudget M J := by
  simp only [phaseSupplierVisitBudget,PhaseSupplier.visitBudget,physicalColumnVisitBudget_nat] <;> rfl

theorem binaryAdvanceGuardBudget_nat (u : ℕ) :
    binaryAdvanceGuardBudget u = BinaryAdvance.guardBudget u := by
  simp only [binaryAdvanceGuardBudget,BinaryAdvance.guardBudget,rationalWorkAllowance_nat] <;> rfl

theorem binaryChooserPrepBudget_nat (N J u : ℕ) :
    binaryChooserPrepBudget N J u = BinaryChooser.prepBudget N J u := by
  simp only [binaryChooserPrepBudget,BinaryChooser.prepBudget,rationalWorkAllowance_nat,rationalSetupCostLeafAllowance_nat] <;> rfl

theorem binaryChooserScoreBudget_nat (N J M u : ℕ) :
    binaryChooserScoreBudget N J M u = BinaryChooser.scoreBudget N J M u := by
  simp only [binaryChooserScoreBudget,BinaryChooser.scoreBudget,rationalWorkAllowance_nat,stepCountsScoreCost_nat,physicalOperandsObjectiveWidth_nat,binaryChooserPrepBudget_nat] <;> rfl

theorem binaryChooserWeightBudget_nat (N u : ℕ) :
    binaryChooserWeightBudget N u = BinaryChooser.weightBudget N u := by
  simp only [binaryChooserWeightBudget,BinaryChooser.weightBudget,rationalWorkAllowance_nat] <;> rfl

theorem binaryChooserVectorBudget_nat (N u : ℕ) :
    binaryChooserVectorBudget N u = BinaryChooser.vectorBudget N u := by
  simp only [binaryChooserVectorBudget,BinaryChooser.vectorBudget,rationalWorkAllowance_nat] <;> rfl

theorem binaryChooserWidth_nat (M J u : ℕ) :
    binaryChooserWidth M J u = BinaryChooser.width M J u := by
  simp only [binaryChooserWidth,BinaryChooser.width,runHeightsScoreBits_nat] <;> rfl

theorem binaryChooserPivotBudget_nat (N J M u : ℕ) :
    binaryChooserPivotBudget N J M u = BinaryChooser.pivotBudget N J M u := by
  simp only [binaryChooserPivotBudget,BinaryChooser.pivotBudget,rationalWorkAllowance_nat,binaryChooserScoreBudget_nat,binaryChooserWeightBudget_nat,binaryChooserVectorBudget_nat,binaryChooserWidth_nat] <;> rfl

theorem binaryChooserBitBudget_nat (N J M u : ℕ) :
    binaryChooserBitBudget N J M u = BinaryChooser.bitBudget N J M u := by
  simp only [binaryChooserBitBudget,BinaryChooser.bitBudget,rationalWorkAllowance_nat,binaryChooserScoreBudget_nat,binaryChooserWidth_nat] <;> rfl

theorem binaryChooserChoiceBudget_nat (N J M u : ℕ) :
    binaryChooserChoiceBudget N J M u = BinaryChooser.choiceBudget N J M u := by
  simp only [binaryChooserChoiceBudget,BinaryChooser.choiceBudget,binaryChooserVectorBudget_nat,binaryChooserPivotBudget_nat,binaryChooserBitBudget_nat] <;> rfl

theorem binaryRoundingStageBits_nat (M J u : ℕ) :
    binaryRoundingStageBits M J u = BinaryRounding.stageBits M J u := by
  simp only [binaryRoundingStageBits,BinaryRounding.stageBits,rationalWorkAllowance_nat,binaryAdvanceGuardBudget_nat,binaryChooserChoiceBudget_nat] <;> rfl

theorem binaryRoundingStageVisits_nat (M J Δ : ℕ) :
    binaryRoundingStageVisits M J Δ = BinaryRounding.stageVisits M J Δ := by
  simp only [binaryRoundingStageVisits,BinaryRounding.stageVisits] <;> rfl

theorem realizedRoundingMetricFee_nat (m J b : ℕ) :
    realizedRoundingMetricFee m J b = RealizedRounding.metricFee m J b := by
  simp only [realizedRoundingMetricFee,RealizedRounding.metricFee,scalarProgramPerGate_nat] <;> rfl

theorem realizedRoundingBinaryBudget_nat (m J Δ U T b : ℕ) :
    realizedRoundingBinaryBudget m J Δ U T b = RealizedRounding.binaryBudget m J Δ U T b := by
  simp only [realizedRoundingBinaryBudget,RealizedRounding.binaryBudget,rationalWorkAllowance_nat,numericScheduleDegree_nat,runHeightsFieldBits_nat,phaseSupplierBinaryBudget_nat,binaryRoundingStageBits_nat,realizedRoundingMetricFee_nat] <;> rfl

theorem realizedRoundingVisitBudget_nat (m J Δ T : ℕ) :
    realizedRoundingVisitBudget m J Δ T = RealizedRounding.visitBudget m J Δ T := by
  simp only [realizedRoundingVisitBudget,RealizedRounding.visitBudget,phaseSupplierVisitBudget_nat,binaryRoundingStageVisits_nat] <;> rfl

end UFL.BinaryNatural
