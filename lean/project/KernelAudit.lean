import UFL.ArrayChooser
import UFL.Augment
import UFL.AugmentEndpoint
import UFL.BinaryAdvance
import UFL.BinaryChooser
import UFL.BinaryCircuit
import UFL.BinaryCopy
import UFL.BinaryDecisions
import UFL.BinaryDivision
import UFL.BinaryEndpoint
import UFL.BinaryFrontProgram
import UFL.BinaryFrontScan
import UFL.BinaryInput
import UFL.BinaryInterpret
import UFL.BinaryNatural
import UFL.BinaryNormalize
import UFL.BinaryPreparing
import UFL.BinaryProduct
import UFL.BinaryRounding
import UFL.BinaryScheduleEnvelope
import UFL.BinaryStreamEndpoint
import UFL.BinaryWords
import UFL.BinaryWork
import UFL.BitEndpointCore
import UFL.BitReceipt
import UFL.BitTapeStore
import UFL.BitmapInput
import UFL.BitmapRows
import UFL.BoundaryBitExtra
import UFL.BoundaryDistances
import UFL.BoundaryGreedy
import UFL.BoundaryHeight
import UFL.BoundaryLeaves
import UFL.BoundaryMeter
import UFL.BoundaryObjective
import UFL.BoundaryPacking
import UFL.BoundaryPrepare
import UFL.BoundaryRanks
import UFL.BoundaryRepeated
import UFL.BoundarySortWork
import UFL.BundleGrid
import UFL.CachedExecution
import UFL.CachedGraphWork
import UFL.CachedReadTrace
import UFL.CentralAudit
import UFL.CentralColumns
import UFL.CentralMembership
import UFL.CentralPolynomial
import UFL.CentralReadout
import UFL.CentralRealized
import UFL.ChosenLaw
import UFL.ClockBits
import UFL.ClockBundle
import UFL.ClockCoefficients
import UFL.ColocatedCost
import UFL.ColumnAssembly
import UFL.ColumnLabels
import UFL.ComparatorMargin
import UFL.CompiledClock
import UFL.CompiledColumn
import UFL.CompiledTaper
import UFL.Completion
import UFL.Complexity
import UFL.ConditioningExample
import UFL.ControlledStep
import UFL.Controller
import UFL.ControllerBinding
import UFL.ControllerFields
import UFL.ControllerPrice
import UFL.ControllerProof
import UFL.ControllerReachable
import UFL.ControllerTape
import UFL.ControllerValue
import UFL.CostCircuit
import UFL.DeRand
import UFL.DeRandReal
import UFL.DenseAlgorithm
import UFL.DenseEndpoint
import UFL.DenseInput
import UFL.DensePipeline
import UFL.DenseSize
import UFL.Drift
import UFL.EndToEnd
import UFL.EndpointConstant
import UFL.EndpointInterval
import UFL.ExecEndpoint
import UFL.ExecPacking
import UFL.ExecPhysical
import UFL.ExecPipeline
import UFL.ExecPipelineContract
import UFL.ExecPipelineProof
import UFL.ExecPrepCache
import UFL.ExecPrepare
import UFL.ExecRunFinish
import UFL.ExecScalarScan
import UFL.ExecSeedApply
import UFL.ExecSeedIdentity
import UFL.ExecSeedScale
import UFL.ExecSeedWeak
import UFL.ExecSelect
import UFL.ExecTerminal
import UFL.ExecWeakReadout
import UFL.FacilityDistanceCost
import UFL.ForecastLaw
import UFL.FrontBitEnvelope
import UFL.FrontListEntry
import UFL.FrontListGrid
import UFL.FrontListPolynomial
import UFL.FrontListPrefix
import UFL.FrontListPrepare
import UFL.GreedyExec
import UFL.GreedyRat
import UFL.Grid
import UFL.GridRounding
import UFL.GridTrajectory
import UFL.InputEnvelope
import UFL.JointStep
import UFL.LPAssignment
import UFL.LPBridge
import UFL.LPDecoder
import UFL.LPEncoding
import UFL.LPInterface
import UFL.LPMatrix
import UFL.LPSize
import UFL.Ledger
import UFL.ListBitmap
import UFL.MaterializedFeed
import UFL.MeasuredEndpoint
import UFL.MeasuredPolynomial
import UFL.MeasuredProgram
import UFL.MetricFeatures
import UFL.Nearest
import UFL.NumericSchedule
import UFL.Opening
import UFL.OptimalEndpoint
import UFL.OuterActual
import UFL.OuterActualProgram
import UFL.OuterAssembly
import UFL.OuterBitmap
import UFL.OuterBitmapAgreement
import UFL.OuterBitmapPipeline
import UFL.OuterBitmapTerminal
import UFL.OuterChoice
import UFL.OuterCost
import UFL.OuterEnumerate
import UFL.OuterFormulas
import UFL.OuterGreedy
import UFL.OuterPolynomial
import UFL.OuterPrice
import UFL.OuterScan
import UFL.OuterSetSlots
import UFL.OuterShared
import UFL.OuterTerminal
import UFL.OuterUniformTransfer
import UFL.OuterWord
import UFL.PhaseSupplier
import UFL.PhysicalAugment
import UFL.PhysicalCollections
import UFL.PhysicalColumn
import UFL.PhysicalFees
import UFL.PhysicalOperands
import UFL.PhysicalStep
import UFL.PhysicalStoreBound
import UFL.PipelineActive
import UFL.PipelineCandidate
import UFL.PipelineMeter
import UFL.PipelinePacking
import UFL.PolynomialEnvelope
import UFL.Precision
import UFL.PrepParams
import UFL.Prepare
import UFL.PreparedSlotRows
import UFL.PreparingBitPolynomial
import UFL.PreparingMeter
import UFL.ProgramClock
import UFL.ProgramGeometry
import UFL.ProgramGlobal
import UFL.ProgramPath
import UFL.ProgramStep
import UFL.ProxyDeviation
import UFL.RatHeight
import UFL.RationalGraph
import UFL.RationalPrimitives
import UFL.RationalProblem
import UFL.RationalRun
import UFL.RationalSetupCost
import UFL.RationalStorage
import UFL.RationalTreeCost
import UFL.RationalWork
import UFL.RawAlgorithm
import UFL.RawBinaryProbe
import UFL.RawRecord
import UFL.RawRoundCost
import UFL.RawValidity
import UFL.RealizedEnvelope
import UFL.RealizedRounding
import UFL.RegretBinaryExpr
import UFL.RegretBinaryFinal
import UFL.RegretBinaryMax
import UFL.RegretBinaryNat
import UFL.RegretBinaryRun
import UFL.RegretBinarySolve
import UFL.RegretBinaryStage
import UFL.RegretBudget
import UFL.RegretCompare
import UFL.RegretEnergy
import UFL.RegretFinish
import UFL.RegretHeight
import UFL.RegretInput
import UFL.RegretOracle
import UFL.RegretPortBank
import UFL.RegretPorts
import UFL.RegretProgram
import UFL.RegretScan
import UFL.RegretSmoke
import UFL.RegretWork
import UFL.RowMoments
import UFL.RunAccuracy
import UFL.RunBitBudget
import UFL.RunBounds
import UFL.RunBudget
import UFL.RunCache
import UFL.RunCost
import UFL.RunCounts
import UFL.RunHeights
import UFL.RunPath
import UFL.RunState
import UFL.RunTypes
import UFL.Scalar
import UFL.ScalarProgram
import UFL.ScaleGrid
import UFL.ScheduleExample
import UFL.ScheduleIndex
import UFL.ScheduleReal
import UFL.ScoreBits
import UFL.ScoreOperands
import UFL.ScoreTape
import UFL.ScoreWork
import UFL.SetGreedy
import UFL.SignedBinary
import UFL.SlotBitmap
import UFL.SlotKernels
import UFL.StageBudget
import UFL.StepCounts
import UFL.StreamSolver
import UFL.SupportedCopy
import UFL.TableDecode
import UFL.TableStream
import UFL.TapePivots
import UFL.TapeReads
import UFL.TapedBits
import UFL.TapedChooser
import UFL.TaperBits
import UFL.TaperHeight
import UFL.TaperProgram
import UFL.TaperScan
import UFL.Terminal
import UFL.TerminalMeter
import UFL.TerminalSeedCertificate
import UFL.UniformBudget
import UFL.WordAddresses
import UFL.WordEnvelope
import UFL.WordStore
import UFL.WordTrace
import UFL.WorkComposition

#check @UFL.BinaryEndpoint.endpoint
#check @UFL.BinaryInput.endpoint
#check @UFL.BinaryScheduleEnvelope.for_table
#check @UFL.BinaryStreamEndpoint.endpoint
#check @UFL.BitmapInput.build_spec
#check @UFL.BitmapRows.all_rows
#check @UFL.CentralPolynomial.for_table
#check @UFL.ControlledStep.physical_controller
#check @UFL.ControllerPrice.batch
#check @UFL.ControllerReachable.at_round
#check @UFL.DenseEndpoint.endpoint
#check @UFL.Drift.graph_rational_step
#check @UFL.EndToEnd.endpoint
#check @UFL.EndpointInterval.bracket
#check @UFL.ExecPipeline.solve_bound
#check @UFL.FrontBitEnvelope.uniform
#check @UFL.InputEnvelope.uniform
#check @UFL.LPInterface.assignment_endpoint
#check @UFL.LPBridge.metric_ufl_integrality_gap
#check @UFL.MeasuredEndpoint.cost_and_operations
#check @UFL.MeasuredPolynomial.endpoint
#check @UFL.OptimalEndpoint.endpoint
#check @UFL.OuterActual.commonPrepared
#check @UFL.OuterActual.correctPrepared
#check @UFL.PhysicalFees.physical_fee_martingale
#check @UFL.PhysicalStoreBound.at_round
#check @UFL.RawBinaryProbe.reachable
#check @UFL.RealizedRounding.end_to_end
#check @UFL.Regret.binary_comparator
#check @UFL.Regret.solve_spec
#check @UFL.RunAccuracy.full_budget
#check @UFL.RunBitBudget.scheduled_height
#check @UFL.RunBudget.charged_total
#check @UFL.ScheduleExample.one_site
#check @UFL.TableDecode.original
#check @UFL.TableStream.comparable
#check @UFL.TapedBits.run
#check @UFL.UniformBudget.uniform
#check @UFL.WordStore.binary_execution_bound
#check @UFL.WordEnvelope.for_table
#print axioms UFL.ArrayChooser.read_set
#print axioms UFL.ArrayChooser.read_ofFn
#print axioms UFL.ArrayChooser.fix_spec
#print axioms UFL.ArrayChooser.choose_spec
#print axioms UFL.ArrayChooser.choose_bound
#print axioms UFL.Augment.opening_gain
#print axioms UFL.Augment.residual_cap
#print axioms UFL.Augment.breakpoint_product
#print axioms UFL.Augment.finite_charge
#print axioms UFL.Augment.interval_charge
#print axioms UFL.Augment.sum_drop
#print axioms UFL.Augment.high_prefix
#print axioms UFL.Augment.charge_log_form
#print axioms UFL.Augment.finite_augmentation
#print axioms UFL.Augment.comparator_cap
#print axioms UFL.Augment.greedy_moves
#print axioms UFL.Augment.compose
#print axioms UFL.Augment.trace_endpoint
#print axioms UFL.BinaryAdvance.row_spec
#print axioms UFL.BinaryAdvance.advance_spec
#print axioms UFL.BinaryChooser.bits_spec
#print axioms UFL.BinaryChooser.choose_spec
#print axioms UFL.BinaryCopy.run_spec
#print axioms UFL.BinaryDivision.division_spec
#print axioms UFL.BinaryDivision.outputs
#print axioms UFL.BinaryDivision.half
#print axioms UFL.BinaryDivision.gcd_pass
#print axioms UFL.BinaryEndpoint.positive_limits
#print axioms UFL.BinaryEndpoint.endpoint
#print axioms UFL.BinaryFrontProgram.execute_spec
#print axioms UFL.BinaryFrontScan.pair_spec
#print axioms UFL.BinaryFrontScan.scan_spec
#print axioms UFL.BinaryFrontScan.all_least
#print axioms UFL.BinaryFrontScan.choose_spec
#print axioms UFL.BinaryFrontScan.prefix_spec
#print axioms UFL.BinaryInput.read
#print axioms UFL.BinaryInput.length
#print axioms UFL.BinaryInput.endpoint
#print axioms UFL.BinaryInterpret.binaryWorkPassCost_value
#print axioms UFL.BinaryInterpret.binaryWorkPassCost_expression
#print axioms UFL.BinaryInterpret.binaryWorkPairCost_value
#print axioms UFL.BinaryInterpret.binaryWorkPairCost_expression
#print axioms UFL.BinaryInterpret.binaryNormalizeAllowance_value
#print axioms UFL.BinaryInterpret.binaryNormalizeAllowance_expression
#print axioms UFL.BinaryInterpret.rationalWorkAllowance_value
#print axioms UFL.BinaryInterpret.rationalWorkAllowance_expression
#print axioms UFL.BinaryInterpret.numericScheduleDegree_value
#print axioms UFL.BinaryInterpret.numericScheduleDegree_expression
#print axioms UFL.BinaryInterpret.clockBitsTermBits_value
#print axioms UFL.BinaryInterpret.clockBitsTermBits_expression
#print axioms UFL.BinaryInterpret.clockBitsSeriesBits_value
#print axioms UFL.BinaryInterpret.clockBitsSeriesBits_expression
#print axioms UFL.BinaryInterpret.clockBitsCoeffBits_value
#print axioms UFL.BinaryInterpret.clockBitsCoeffBits_expression
#print axioms UFL.BinaryInterpret.taperHeightBreakBits_value
#print axioms UFL.BinaryInterpret.taperHeightBreakBits_expression
#print axioms UFL.BinaryInterpret.taperHeightCandidateBits_value
#print axioms UFL.BinaryInterpret.taperHeightCandidateBits_expression
#print axioms UFL.BinaryInterpret.taperHeightMarginalBits_value
#print axioms UFL.BinaryInterpret.taperHeightMarginalBits_expression
#print axioms UFL.BinaryInterpret.scoreBitsRowBits_value
#print axioms UFL.BinaryInterpret.scoreBitsRowBits_expression
#print axioms UFL.BinaryInterpret.runHeightsClkBits_value
#print axioms UFL.BinaryInterpret.runHeightsClkBits_expression
#print axioms UFL.BinaryInterpret.runHeightsInitialBits_value
#print axioms UFL.BinaryInterpret.runHeightsInitialBits_expression
#print axioms UFL.BinaryInterpret.runHeightsFieldBits_value
#print axioms UFL.BinaryInterpret.runHeightsFieldBits_expression
#print axioms UFL.BinaryInterpret.runHeightsScoreBits_value
#print axioms UFL.BinaryInterpret.runHeightsScoreBits_expression
#print axioms UFL.BinaryInterpret.stepCountsScoreCost_value
#print axioms UFL.BinaryInterpret.stepCountsScoreCost_expression
#print axioms UFL.BinaryInterpret.physicalOperandsObjectiveWidth_value
#print axioms UFL.BinaryInterpret.physicalOperandsObjectiveWidth_expression
#print axioms UFL.BinaryInterpret.scalarProgramPerGate_value
#print axioms UFL.BinaryInterpret.scalarProgramPerGate_expression
#print axioms UFL.BinaryInterpret.rationalSetupCostLeafAllowance_value
#print axioms UFL.BinaryInterpret.rationalSetupCostLeafAllowance_expression
#print axioms UFL.BinaryInterpret.compiledClockLengthBound_value
#print axioms UFL.BinaryInterpret.compiledClockLengthBound_expression
#print axioms UFL.BinaryInterpret.compiledTaperKnotCount_value
#print axioms UFL.BinaryInterpret.compiledTaperKnotCount_expression
#print axioms UFL.BinaryInterpret.compiledTaperKnotWidth_value
#print axioms UFL.BinaryInterpret.compiledTaperKnotWidth_expression
#print axioms UFL.BinaryInterpret.compiledTaperRootWidth_value
#print axioms UFL.BinaryInterpret.compiledTaperRootWidth_expression
#print axioms UFL.BinaryInterpret.compiledTaperTrialWidth_value
#print axioms UFL.BinaryInterpret.compiledTaperTrialWidth_expression
#print axioms UFL.BinaryInterpret.compiledTaperMassWidth_value
#print axioms UFL.BinaryInterpret.compiledTaperMassWidth_expression
#print axioms UFL.BinaryInterpret.compiledTaperTestedWidth_value
#print axioms UFL.BinaryInterpret.compiledTaperTestedWidth_expression
#print axioms UFL.BinaryInterpret.compiledTaperLengthBound_value
#print axioms UFL.BinaryInterpret.compiledTaperLengthBound_expression
#print axioms UFL.BinaryInterpret.compiledColumnLengthBound_value
#print axioms UFL.BinaryInterpret.compiledColumnLengthBound_expression
#print axioms UFL.BinaryInterpret.clockBundleInputWidth_value
#print axioms UFL.BinaryInterpret.clockBundleInputWidth_expression
#print axioms UFL.BinaryInterpret.clockBundleCallBudget_value
#print axioms UFL.BinaryInterpret.clockBundleCallBudget_expression
#print axioms UFL.BinaryInterpret.physicalColumnBinaryBudget_value
#print axioms UFL.BinaryInterpret.physicalColumnBinaryBudget_expression
#print axioms UFL.BinaryInterpret.physicalColumnVisitBudget_value
#print axioms UFL.BinaryInterpret.physicalColumnVisitBudget_expression
#print axioms UFL.BinaryInterpret.phaseSupplierSmallFee_value
#print axioms UFL.BinaryInterpret.phaseSupplierSmallFee_expression
#print axioms UFL.BinaryInterpret.phaseSupplierBinaryBudget_value
#print axioms UFL.BinaryInterpret.phaseSupplierBinaryBudget_expression
#print axioms UFL.BinaryInterpret.phaseSupplierVisitBudget_value
#print axioms UFL.BinaryInterpret.phaseSupplierVisitBudget_expression
#print axioms UFL.BinaryInterpret.binaryAdvanceGuardBudget_value
#print axioms UFL.BinaryInterpret.binaryAdvanceGuardBudget_expression
#print axioms UFL.BinaryInterpret.binaryChooserPrepBudget_value
#print axioms UFL.BinaryInterpret.binaryChooserPrepBudget_expression
#print axioms UFL.BinaryInterpret.binaryChooserScoreBudget_value
#print axioms UFL.BinaryInterpret.binaryChooserScoreBudget_expression
#print axioms UFL.BinaryInterpret.binaryChooserWeightBudget_value
#print axioms UFL.BinaryInterpret.binaryChooserWeightBudget_expression
#print axioms UFL.BinaryInterpret.binaryChooserVectorBudget_value
#print axioms UFL.BinaryInterpret.binaryChooserVectorBudget_expression
#print axioms UFL.BinaryInterpret.binaryChooserWidth_value
#print axioms UFL.BinaryInterpret.binaryChooserWidth_expression
#print axioms UFL.BinaryInterpret.binaryChooserPivotBudget_value
#print axioms UFL.BinaryInterpret.binaryChooserPivotBudget_expression
#print axioms UFL.BinaryInterpret.binaryChooserBitBudget_value
#print axioms UFL.BinaryInterpret.binaryChooserBitBudget_expression
#print axioms UFL.BinaryInterpret.binaryChooserChoiceBudget_value
#print axioms UFL.BinaryInterpret.binaryChooserChoiceBudget_expression
#print axioms UFL.BinaryInterpret.binaryRoundingStageBits_value
#print axioms UFL.BinaryInterpret.binaryRoundingStageBits_expression
#print axioms UFL.BinaryInterpret.binaryRoundingStageVisits_value
#print axioms UFL.BinaryInterpret.binaryRoundingStageVisits_expression
#print axioms UFL.BinaryInterpret.realizedRoundingMetricFee_value
#print axioms UFL.BinaryInterpret.realizedRoundingMetricFee_expression
#print axioms UFL.BinaryInterpret.realizedRoundingBinaryBudget_value
#print axioms UFL.BinaryInterpret.realizedRoundingBinaryBudget_expression
#print axioms UFL.BinaryInterpret.realizedRoundingVisitBudget_value
#print axioms UFL.BinaryInterpret.realizedRoundingVisitBudget_expression
#print axioms UFL.BinaryNatural.binaryWorkPassCost_nat
#print axioms UFL.BinaryNatural.binaryWorkPairCost_nat
#print axioms UFL.BinaryNatural.binaryNormalizeAllowance_nat
#print axioms UFL.BinaryNatural.rationalWorkAllowance_nat
#print axioms UFL.BinaryNatural.numericScheduleDegree_nat
#print axioms UFL.BinaryNatural.clockBitsTermBits_nat
#print axioms UFL.BinaryNatural.clockBitsSeriesBits_nat
#print axioms UFL.BinaryNatural.clockBitsCoeffBits_nat
#print axioms UFL.BinaryNatural.taperHeightBreakBits_nat
#print axioms UFL.BinaryNatural.taperHeightCandidateBits_nat
#print axioms UFL.BinaryNatural.taperHeightMarginalBits_nat
#print axioms UFL.BinaryNatural.scoreBitsRowBits_nat
#print axioms UFL.BinaryNatural.runHeightsClkBits_nat
#print axioms UFL.BinaryNatural.runHeightsInitialBits_nat
#print axioms UFL.BinaryNatural.runHeightsFieldBits_nat
#print axioms UFL.BinaryNatural.runHeightsScoreBits_nat
#print axioms UFL.BinaryNatural.stepCountsScoreCost_nat
#print axioms UFL.BinaryNatural.physicalOperandsObjectiveWidth_nat
#print axioms UFL.BinaryNatural.scalarProgramPerGate_nat
#print axioms UFL.BinaryNatural.rationalSetupCostLeafAllowance_nat
#print axioms UFL.BinaryNatural.compiledClockLengthBound_nat
#print axioms UFL.BinaryNatural.compiledTaperKnotCount_nat
#print axioms UFL.BinaryNatural.compiledTaperKnotWidth_nat
#print axioms UFL.BinaryNatural.compiledTaperRootWidth_nat
#print axioms UFL.BinaryNatural.compiledTaperTrialWidth_nat
#print axioms UFL.BinaryNatural.compiledTaperMassWidth_nat
#print axioms UFL.BinaryNatural.compiledTaperTestedWidth_nat
#print axioms UFL.BinaryNatural.compiledTaperLengthBound_nat
#print axioms UFL.BinaryNatural.compiledColumnLengthBound_nat
#print axioms UFL.BinaryNatural.clockBundleInputWidth_nat
#print axioms UFL.BinaryNatural.clockBundleCallBudget_nat
#print axioms UFL.BinaryNatural.physicalColumnBinaryBudget_nat
#print axioms UFL.BinaryNatural.physicalColumnVisitBudget_nat
#print axioms UFL.BinaryNatural.phaseSupplierSmallFee_nat
#print axioms UFL.BinaryNatural.phaseSupplierBinaryBudget_nat
#print axioms UFL.BinaryNatural.phaseSupplierVisitBudget_nat
#print axioms UFL.BinaryNatural.binaryAdvanceGuardBudget_nat
#print axioms UFL.BinaryNatural.binaryChooserPrepBudget_nat
#print axioms UFL.BinaryNatural.binaryChooserScoreBudget_nat
#print axioms UFL.BinaryNatural.binaryChooserWeightBudget_nat
#print axioms UFL.BinaryNatural.binaryChooserVectorBudget_nat
#print axioms UFL.BinaryNatural.binaryChooserWidth_nat
#print axioms UFL.BinaryNatural.binaryChooserPivotBudget_nat
#print axioms UFL.BinaryNatural.binaryChooserBitBudget_nat
#print axioms UFL.BinaryNatural.binaryChooserChoiceBudget_nat
#print axioms UFL.BinaryNatural.binaryRoundingStageBits_nat
#print axioms UFL.BinaryNatural.binaryRoundingStageVisits_nat
#print axioms UFL.BinaryNatural.realizedRoundingMetricFee_nat
#print axioms UFL.BinaryNatural.realizedRoundingBinaryBudget_nat
#print axioms UFL.BinaryNatural.realizedRoundingVisitBudget_nat
#print axioms UFL.BinaryNormalize.normalize
#print axioms UFL.BinaryPreparing.prepare_spec
#print axioms UFL.BinaryProduct.ones
#print axioms UFL.BinaryProduct.difference_ok
#print axioms UFL.BinaryProduct.addition
#print axioms UFL.BinaryProduct.multiplication
#print axioms UFL.BinaryRounding.allowance_mono
#print axioms UFL.BinaryRounding.choice_mono
#print axioms UFL.BinaryRounding.execution
#print axioms UFL.BinaryScheduleEnvelope.for_table
#print axioms UFL.BinaryStreamEndpoint.invoked
#print axioms UFL.BinaryStreamEndpoint.endpoint
#print axioms UFL.BinaryWords.bit_lt
#print axioms UFL.BinaryWords.val_lt
#print axioms UFL.BinaryWords.bit_parity
#print axioms UFL.BinaryWords.encode_val
#print axioms UFL.BinaryWords.cell
#print axioms UFL.BinaryWords.split_word
#print axioms UFL.BinaryWords.sub_spec
#print axioms UFL.BinaryWords.subtract_or_keep
#print axioms UFL.BinaryWork.encode_length
#print axioms UFL.BinaryWork.division
#print axioms UFL.BinaryWork.gcd_cost
#print axioms UFL.BitEndpointCore.valid
#print axioms UFL.BitEndpointCore.openings
#print axioms UFL.BitEndpointCore.output_identity
#print axioms UFL.BitEndpointCore.merge_limit
#print axioms UFL.BitEndpointCore.cost
#print axioms UFL.BitReceipt.close
#print axioms UFL.BitTapeStore.put_spec
#print axioms UFL.BitTapeStore.unpack_value
#print axioms UFL.BitmapInput.pad_spec
#print axioms UFL.BitmapInput.normalize_spec
#print axioms UFL.BitmapInput.positions_all
#print axioms UFL.BitmapInput.domain_spec
#print axioms UFL.BitmapInput.indices
#print axioms UFL.BitmapInput.build_spec
#print axioms UFL.BitmapRows.row
#print axioms UFL.BitmapRows.all_rows
#print axioms UFL.BoundaryBitExtra.ceilPass_spec
#print axioms UFL.BoundaryBitExtra.copy_operand
#print axioms UFL.BoundaryBitExtra.copyPass_spec
#print axioms UFL.BoundaryBitExtra.tie_code_lt
#print axioms UFL.BoundaryBitExtra.natBits
#print axioms UFL.BoundaryBitExtra.prepareCopy_spec
#print axioms UFL.BoundaryDistances.near_eq
#print axioms UFL.BoundaryDistances.near_ticks
#print axioms UFL.BoundaryDistances.sum_value
#print axioms UFL.BoundaryDistances.sum_ticks
#print axioms UFL.BoundaryDistances.score_eq
#print axioms UFL.BoundaryDistances.score_ticks
#print axioms UFL.BoundaryDistances.greedy_distance_reads
#print axioms UFL.BoundaryGreedy.all_value
#print axioms UFL.BoundaryGreedy.all_ticks
#print axioms UFL.BoundaryGreedy.keep_mem
#print axioms UFL.BoundaryGreedy.keep_ticks
#print axioms UFL.BoundaryGreedy.maximal_spec
#print axioms UFL.BoundaryGreedy.max_eq
#print axioms UFL.BoundaryGreedy.max_ticks
#print axioms UFL.BoundaryGreedy.step_eq
#print axioms UFL.BoundaryGreedy.step_ticks
#print axioms UFL.BoundaryGreedy.run_eq
#print axioms UFL.BoundaryGreedy.run_ticks
#print axioms UFL.BoundaryGreedy.score_probe_bound
#print axioms UFL.BoundaryHeight.near_fits
#print axioms UFL.BoundaryHeight.clipped_fits
#print axioms UFL.BoundaryHeight.score_fits
#print axioms UFL.BoundaryHeight.state_fits
#print axioms UFL.BoundaryHeight.scale_fits
#print axioms UFL.BoundaryHeight.scaled_fee_fits
#print axioms UFL.BoundaryHeight.trim_fits
#print axioms UFL.BoundaryHeight.snapped_operand_fits
#print axioms UFL.BoundaryHeight.radius_fits
#print axioms UFL.BoundaryHeight.cached_radius
#print axioms UFL.BoundaryHeight.prepare_radius_fits
#print axioms UFL.BoundaryHeight.cross_operands
#print axioms UFL.BoundaryLeaves.rep_profile
#print axioms UFL.BoundaryLeaves.assign_profile
#print axioms UFL.BoundaryLeaves.unserved_eq
#print axioms UFL.BoundaryLeaves.unserved_budget
#print axioms UFL.BoundaryLeaves.slotMem_spec
#print axioms UFL.BoundaryLeaves.slotMem_ticks
#print axioms UFL.BoundaryLeaves.full_spec
#print axioms UFL.BoundaryLeaves.integral_profile
#print axioms UFL.BoundaryMeter.map_value
#print axioms UFL.BoundaryMeter.map_calls
#print axioms UFL.BoundaryMeter.scan_value
#print axioms UFL.BoundaryMeter.scan_cost_calls
#print axioms UFL.BoundaryMeter.prefix_value
#print axioms UFL.BoundaryMeter.prefix_budget
#print axioms UFL.BoundaryMeter.orbit_value
#print axioms UFL.BoundaryMeter.iter_budget
#print axioms UFL.BoundaryMeter.orbit_calls
#print axioms UFL.BoundaryObjective.value_eq
#print axioms UFL.BoundaryObjective.read_budget
#print axioms UFL.BoundaryObjective.scan_eq
#print axioms UFL.BoundaryObjective.scan_ticks
#print axioms UFL.BoundaryObjective.scalar_reads
#print axioms UFL.BoundaryPacking.apart_eq
#print axioms UFL.BoundaryPacking.apart_ticks
#print axioms UFL.BoundaryPacking.survivors_eq
#print axioms UFL.BoundaryPacking.survivors_ticks
#print axioms UFL.BoundaryPacking.pack_value
#print axioms UFL.BoundaryPacking.pack_budget
#print axioms UFL.BoundaryPrepare.copy_profile
#print axioms UFL.BoundaryPrepare.group_value
#print axioms UFL.BoundaryPrepare.group_ticks
#print axioms UFL.BoundaryPrepare.map_ticks_le
#print axioms UFL.BoundaryPrepare.unions_mem
#print axioms UFL.BoundaryPrepare.active_profile
#print axioms UFL.BoundaryPrepare.cached_rows
#print axioms UFL.BoundaryPrepare.cached_A
#print axioms UFL.BoundaryPrepare.prepared_row
#print axioms UFL.BoundaryPrepare.nearest_row_profile
#print axioms UFL.BoundaryRanks.least_ticks
#print axioms UFL.BoundaryRanks.least_spec
#print axioms UFL.BoundaryRanks.items_length
#print axioms UFL.BoundaryRanks.items_mem
#print axioms UFL.BoundaryRanks.items_ne
#print axioms UFL.BoundaryRanks.choose_ticks
#print axioms UFL.BoundaryRanks.choose_eq
#print axioms UFL.BoundaryRanks.firstK_profile
#print axioms UFL.BoundaryRepeated.seek_unique
#print axioms UFL.BoundaryRepeated.seek_ticks
#print axioms UFL.BoundaryRepeated.search_eq
#print axioms UFL.BoundaryRepeated.search_ticks
#print axioms UFL.BoundaryRepeated.prefix_rank_bound
#print axioms UFL.BoundarySortWork.merge_spec
#print axioms UFL.BoundarySortWork.native_merge_spec
#print axioms UFL.BoundarySortWork.sort_spec
#print axioms UFL.BoundarySortWork.finite_spec
#print axioms UFL.BoundarySortWork.rank_items_spec
#print axioms UFL.BundleGrid.location_mem
#print axioms UFL.BundleGrid.group_card
#print axioms UFL.BundleGrid.group_disjoint
#print axioms UFL.BundleGrid.group_sum
#print axioms UFL.BundleGrid.initial
#print axioms UFL.CachedExecution.step_state
#print axioms UFL.CachedExecution.step_cost
#print axioms UFL.CachedExecution.run_meter_spec
#print axioms UFL.CachedExecution.round_mono
#print axioms UFL.CachedExecution.scheduled_meter
#print axioms UFL.CachedGraphWork.scored_search_spec
#print axioms UFL.CachedGraphWork.scored_column_spec
#print axioms UFL.CachedGraphWork.matrix_charge
#print axioms UFL.CachedReadTrace.raw_fields
#print axioms UFL.CachedReadTrace.residual_reads
#print axioms UFL.CachedReadTrace.initial_sweep
#print axioms UFL.CachedReadTrace.plan_spec
#print axioms UFL.CachedReadTrace.tournament_spec
#print axioms UFL.CachedReadTrace.address_count
#print axioms UFL.CachedReadTrace.phase_residuals
#print axioms UFL.CachedReadTrace.probe_reads
#print axioms UFL.CachedReadTrace.slot_injective
#print axioms UFL.CachedReadTrace.tracked_probe
#print axioms UFL.CentralAudit.covers_reads
#print axioms UFL.CentralAudit.end_state
#print axioms UFL.CentralColumns.materialized
#print axioms UFL.CentralColumns.cell_cost
#print axioms UFL.CentralColumns.same_work
#print axioms UFL.CentralColumns.mono
#print axioms UFL.CentralColumns.tight_total
#print axioms UFL.CentralColumns.total
#print axioms UFL.CentralMembership.guard_spec
#print axioms UFL.CentralMembership.covers_order
#print axioms UFL.CentralMembership.one_pass
#print axioms UFL.CentralMembership.duel_count
#print axioms UFL.CentralMembership.actions_spec
#print axioms UFL.CentralMembership.total
#print axioms UFL.CentralPolynomial.extra_eval
#print axioms UFL.CentralPolynomial.form_mono
#print axioms UFL.CentralPolynomial.extra_mono
#print axioms UFL.CentralPolynomial.budget
#print axioms UFL.CentralPolynomial.shared_table
#print axioms UFL.CentralPolynomial.for_table
#print axioms UFL.CentralReadout.all_ids
#print axioms UFL.CentralReadout.ids_nodup
#print axioms UFL.CentralReadout.scan_spec
#print axioms UFL.CentralReadout.words_spec
#print axioms UFL.CentralReadout.extractCols_spec
#print axioms UFL.CentralReadout.physical
#print axioms UFL.CentralRealized.shared
#print axioms UFL.CentralRealized.same
#print axioms UFL.ChosenLaw.vertex_all
#print axioms UFL.ChosenLaw.swap_mean
#print axioms UFL.ChosenLaw.selected
#print axioms UFL.ClockBits.moment_term_fits
#print axioms UFL.ClockBits.exp_fits
#print axioms UFL.ClockBits.moment_fits
#print axioms UFL.ClockBits.a_fits
#print axioms UFL.ClockBits.p_fits
#print axioms UFL.ClockBits.clock_fits
#print axioms UFL.ClockBits.coeffs_fits
#print axioms UFL.ClockBits.schedule_fits
#print axioms UFL.ClockBits.counted_power
#print axioms UFL.ClockBits.counted_fact
#print axioms UFL.ClockBits.exp_eval
#print axioms UFL.ClockBits.shifted_eval
#print axioms UFL.ClockBits.p_eval
#print axioms UFL.ClockBits.a_eval
#print axioms UFL.ClockBundle.build_spec
#print axioms UFL.ClockCoefficients.A_lip
#print axioms UFL.ClockCoefficients.B_lip
#print axioms UFL.ClockCoefficients.true_taper_bounds
#print axioms UFL.ClockCoefficients.clamp
#print axioms UFL.ClockCoefficients.coeffs
#print axioms UFL.ColocatedCost.is_zero
#print axioms UFL.ColocatedCost.eligible_spec
#print axioms UFL.ColocatedCost.selection
#print axioms UFL.ColumnAssembly.serialize
#print axioms UFL.ColumnAssembly.assembly
#print axioms UFL.ColumnAssembly.physical
#print axioms UFL.ColumnLabels.total_map
#print axioms UFL.ColumnLabels.knot_map
#print axioms UFL.ColumnLabels.root_map
#print axioms UFL.ColumnLabels.all_candidates
#print axioms UFL.ColumnLabels.accept_map
#print axioms UFL.ColumnLabels.best_map
#print axioms UFL.ColumnLabels.natural
#print axioms UFL.ColumnLabels.fixed
#print axioms UFL.ColumnLabels.indexed
#print axioms UFL.ColumnLabels.count_independent
#print axioms UFL.ColumnLabels.fill_spec
#print axioms UFL.ColumnLabels.column_spec
#print axioms UFL.ColumnLabels.tagged
#print axioms UFL.ComparatorMargin.absorb
#print axioms UFL.CompiledClock.power_value
#print axioms UFL.CompiledClock.fact_value
#print axioms UFL.CompiledClock.exp_value
#print axioms UFL.CompiledClock.moment_value
#print axioms UFL.CompiledClock.power_size
#print axioms UFL.CompiledClock.factor_size
#print axioms UFL.CompiledClock.exp_size
#print axioms UFL.CompiledClock.moment_size
#print axioms UFL.CompiledClock.power_leaves
#print axioms UFL.CompiledClock.factor_leaves
#print axioms UFL.CompiledClock.series_leaves
#print axioms UFL.CompiledClock.program_value
#print axioms UFL.CompiledClock.program_size
#print axioms UFL.CompiledClock.program_leaves
#print axioms UFL.CompiledClock.execution
#print axioms UFL.CompiledColumn.equal_zero_value
#print axioms UFL.CompiledColumn.colocated_value
#print axioms UFL.CompiledColumn.program_value
#print axioms UFL.CompiledColumn.program_size
#print axioms UFL.CompiledColumn.program_leaves
#print axioms UFL.CompiledColumn.execution
#print axioms UFL.CompiledTaper.total_size
#print axioms UFL.CompiledTaper.knot_count
#print axioms UFL.CompiledTaper.knot_size
#print axioms UFL.CompiledTaper.root_size
#print axioms UFL.CompiledTaper.candidate_count
#print axioms UFL.CompiledTaper.candidate_size
#print axioms UFL.CompiledTaper.accepted_size
#print axioms UFL.CompiledTaper.best_size
#print axioms UFL.CompiledTaper.search_size
#print axioms UFL.CompiledTaper.total_leaves
#print axioms UFL.CompiledTaper.search_leaves
#print axioms UFL.CompiledTaper.execution
#print axioms UFL.weighted_completion
#print axioms UFL.Complexity.coverExp_spec
#print axioms UFL.Complexity.four_exp
#print axioms UFL.Complexity.grid_is_dyadic
#print axioms UFL.Complexity.side_bounds
#print axioms UFL.Complexity.horizon_bounds
#print axioms UFL.Complexity.hundred_inverse_le_side
#print axioms UFL.Complexity.pruning_budget
#print axioms UFL.Complexity.grid_drift_budget
#print axioms UFL.Complexity.square_le_tail_den
#print axioms UFL.Complexity.completion_budget
#print axioms UFL.Complexity.grid_polynomial
#print axioms UFL.Complexity.step_polynomial
#print axioms UFL.Complexity.rounds_polynomial
#print axioms UFL.Complexity.exact_time
#print axioms UFL.Complexity.step_budget
#print axioms UFL.Complexity.precision_guarantee
#print axioms UFL.Complexity.precision_polynomial
#print axioms UFL.Complexity.taylor_degree_bits
#print axioms UFL.Complexity.projectedWidth_closed
#print axioms UFL.Complexity.guard_bits
#print axioms UFL.Complexity.product_fits
#print axioms UFL.Complexity.sum_fits
#print axioms UFL.Complexity.sumEnvelope_fits
#print axioms UFL.Complexity.second_moment_fits
#print axioms UFL.Complexity.discount_fits
#print axioms UFL.Complexity.terminal_discount_bits
#print axioms UFL.Complexity.supported_binary_choice
#print axioms UFL.Complexity.accumulated_error
#print axioms UFL.ConditioningExample.radius
#print axioms UFL.ConditioningExample.conditioned_drift
#print axioms UFL.ConditioningExample.unconditional_drift
#print axioms UFL.ConditioningExample.wrong_degree_probability
#print axioms UFL.ControlledStep.pivot_map
#print axioms UFL.ControlledStep.physical_controller
#print axioms UFL.Controller.Data.distinct
#print axioms UFL.Controller.Data.retain_equiv
#print axioms UFL.ControllerBinding.cap_eq
#print axioms UFL.ControllerBinding.set_eq
#print axioms UFL.ControllerBinding.sub
#print axioms UFL.ControllerBinding.row_error
#print axioms UFL.ControllerFields.field_fits
#print axioms UFL.ControllerFields.word_size
#print axioms UFL.ControllerFields.correct
#print axioms UFL.ControllerPrice.slots_le_layout
#print axioms UFL.ControllerPrice.batch
#print axioms UFL.Controller.Data.ahead_self
#print axioms UFL.Controller.Data.ahead_trans
#print axioms UFL.Controller.Data.improve_spec
#print axioms UFL.Controller.Data.fold_spec
#print axioms UFL.Controller.Data.pivot_ahead
#print axioms UFL.Controller.Data.probability_sum
#print axioms UFL.Controller.Data.pivot_positive
#print axioms UFL.Controller.Data.pivot_mean
#print axioms UFL.Controller.Data.choose_spec
#print axioms UFL.ControllerReachable.width_le
#print axioms UFL.ControllerReachable.price
#print axioms UFL.ControllerReachable.at_round
#print axioms UFL.ControllerTape.read_many
#print axioms UFL.Controller.Data.list_linear
#print axioms UFL.Controller.Data.eligible_linear
#print axioms UFL.Controller.Data.list_rows
#print axioms UFL.Controller.Data.vertex_value
#print axioms UFL.DeRand.mix_constant
#print axioms UFL.DeRand.mix_add
#print axioms UFL.DeRand.mix_mono
#print axioms UFL.DeRand.atom_interpolates
#print axioms UFL.DeRand.forecast_interpolates
#print axioms UFL.DeRand.productMean_forecast
#print axioms UFL.DeRand.chosen_le_mean
#print axioms UFL.DeRand.valid_set
#print axioms UFL.DeRand.greedy_le
#print axioms UFL.DeRand.set_compatible
#print axioms UFL.DeRand.compatible_trans
#print axioms UFL.DeRand.greedy_compatible
#print axioms UFL.DeRand.bit_of_mem
#print axioms UFL.DeRand.full_vertex
#print axioms UFL.DeRand.compatible_weight_pos
#print axioms UFL.DeRand.full_supported
#print axioms UFL.DeRand.covered_set
#print axioms UFL.DeRand.productMean_mono_vertex
#print axioms UFL.DeRand.productMean_add_const
#print axioms UFL.DeRand.surrogate_error_once
#print axioms UFL.DeRand.forecast_append
#print axioms UFL.DeRand.linearTerms_value
#print axioms UFL.DeRand.atom_two_vertex
#print axioms UFL.DeRand.innerPairs_value
#print axioms UFL.DeRand.productTerms_value
#print axioms UFL.DeRand.clientRow_vertex
#print axioms UFL.DeRand.clientRows_vertex
#print axioms UFL.DeRand.stage_vertex
#print axioms UFL.DeRand.innerPairs_length
#print axioms UFL.DeRand.productTerms_length
#print axioms UFL.DeRand.linearTerms_length
#print axioms UFL.DeRand.clientRow_length
#print axioms UFL.DeRand.bestSource_mem
#print axioms UFL.DeRand.bestSource_le
#print axioms UFL.DeRand.sourceSum_mono
#print axioms UFL.DeRand.sourceSum_add_const
#print axioms UFL.DeRand.sourceSum_const
#print axioms UFL.DeRand.full_stage_error
#print axioms UFL.DeRand.full_stage_real
#print axioms UFL.DeRand.fast_stage_real
#print axioms UFL.DeRand.coefficient_error
#print axioms UFL.DenseEndpoint.pack_view
#print axioms UFL.DenseEndpoint.from_cost
#print axioms UFL.DenseEndpoint.infeasible
#print axioms UFL.DenseEndpoint.endpoint
#print axioms UFL.DensePipeline.cost_bound
#print axioms UFL.DensePipeline.checked_solve
#print axioms UFL.DensePipeline.checked_cost
#print axioms UFL.DenseSize.nonempty_field
#print axioms UFL.DenseSize.covers
#print axioms UFL.Drift.mean_bit
#print axioms UFL.Drift.edge_graph
#print axioms UFL.Drift.edge_first
#print axioms UFL.Drift.edge_pair
#print axioms UFL.Drift.clip_taper
#print axioms UFL.Drift.taper_line
#print axioms UFL.Drift.survivor_identity
#print axioms UFL.Drift.tracked_identity
#print axioms UFL.Drift.selected_delta
#print axioms UFL.Drift.frozenDelta_le_charge
#print axioms UFL.Drift.mean_pivot_le
#print axioms UFL.Drift.mean_graph_le
#print axioms UFL.Drift.single_pivot_drift
#print axioms UFL.Drift.metric_single_pivot
#print axioms UFL.Drift.tracked_subset_row
#print axioms UFL.Drift.post_subset
#print axioms UFL.Drift.mean_isPivot
#print axioms UFL.Drift.frozen_post
#print axioms UFL.Drift.clock_for_state
#print axioms UFL.Drift.clock_point
#print axioms UFL.Drift.clock_mean
#print axioms UFL.Drift.metric_clocked_step
#print axioms UFL.Drift.mean_killed
#print axioms UFL.Drift.survival_for
#print axioms UFL.Drift.original_survival
#print axioms UFL.Drift.wrong_side_loss
#print axioms UFL.Drift.approximate_internal
#print axioms UFL.Drift.postAt_subset_row
#print axioms UFL.Drift.rational_survival
#print axioms UFL.Drift.rational_mass_decay
#print axioms UFL.Drift.approximate_frozen
#print axioms UFL.Drift.mean_chargeAt
#print axioms UFL.Drift.mean_internalFlag
#print axioms UFL.Drift.approximate_point
#print axioms UFL.Drift.graph_rational_step
#print axioms UFL.EndToEnd.endpoint
#print axioms UFL.EndpointConstant.exists_root
#print axioms UFL.EndpointConstant.unique_root
#print axioms UFL.EndpointConstant.root_eq
#print axioms UFL.EndpointConstant.fixed_point
#print axioms UFL.EndpointConstant.fixed_point_unique
#print axioms UFL.EndpointInterval.bracket
#print axioms UFL.ExecEndpoint.from_weak
#print axioms UFL.ExecPacking.pack_spec
#print axioms UFL.ExecPacking.sites_spec
#print axioms UFL.ExecPipeline.asPhysical_active
#print axioms UFL.ExecPipeline.physical_as
#print axioms UFL.ExecPipeline.grid_pos
#print axioms UFL.ExecPipeline.runState_eq
#print axioms UFL.ExecPipeline.stateFrom_eq
#print axioms UFL.ExecPipeline.seed_view
#print axioms UFL.ExecPipeline.scan_le
#print axioms UFL.ExecPipeline.cost_eq
#print axioms UFL.ExecPipeline.positive_facilities
#print axioms UFL.ExecPipeline.scan_bound
#print axioms UFL.ExecPipeline.solve_bound_of_finish
#print axioms UFL.ExecPipeline.solve_bound
#print axioms UFL.ExecPrepare.code_inj
#print axioms UFL.ExecPipeline.actual_finish
#print axioms UFL.ExecPipeline.fractional_eq
#print axioms UFL.ExecPipeline.stateCost_cast
#print axioms UFL.ExecPipeline.scan_bound_of_weak
#print axioms UFL.ExecPipeline.actual_valid
#print axioms UFL.ExecPipeline.seed_physical
#print axioms UFL.ExecSeedScale.cast_tol
#print axioms UFL.ExecSeedScale.tolerances
#print axioms UFL.ExecPipeline.valid_of_finished
#print axioms UFL.ExecPipeline.weak_of_finished
#print axioms UFL.ExecSelect.select_spec
#print axioms UFL.ExecSelect.key_injective
#print axioms UFL.ExecSelect.argmin_spec
#print axioms UFL.ExecSelect.prefix_spec
#print axioms UFL.ExecTerminal.balls_nonempty
#print axioms UFL.ExecTerminal.assigned
#print axioms UFL.ExecTerminal.priced_finish
#print axioms UFL.ExecPipeline.inherit_valid
#print axioms UFL.ExecPipeline.read_valid
#print axioms UFL.FacilityDistanceCost.row_value
#print axioms UFL.FacilityDistanceCost.maximum_le
#print axioms UFL.FacilityDistanceCost.maximum_nonneg
#print axioms UFL.FacilityDistanceCost.pair_value
#print axioms UFL.FacilityDistanceCost.pair_size
#print axioms UFL.FacilityDistanceCost.pair_leaves
#print axioms UFL.FacilityDistanceCost.execution
#print axioms UFL.ForecastLaw.cast_survive
#print axioms UFL.ForecastLaw.expected_survive
#print axioms UFL.ForecastLaw.expected_pair
#print axioms UFL.ForecastLaw.atom_mean
#print axioms UFL.ForecastLaw.forecast_mean
#print axioms UFL.ForecastLaw.fast_mean
#print axioms UFL.FrontBitEnvelope.raw_bound
#print axioms UFL.FrontBitEnvelope.uniform
#print axioms UFL.FrontListEntry.dense
#print axioms UFL.FrontListGrid.emit_spec
#print axioms UFL.FrontListGrid.rows_spec
#print axioms UFL.FrontListGrid.active_spec
#print axioms UFL.FrontListGrid.length_bound
#print axioms UFL.FrontListGrid.present_mem
#print axioms UFL.FrontListPolynomial.exact_extra
#print axioms UFL.FrontListPolynomial.uniform
#print axioms UFL.FrontListPrefix.choose_spec
#print axioms UFL.FrontListPrefix.without_spec
#print axioms UFL.FrontListPrefix.prefix_spec
#print axioms UFL.FrontListPrepare.radius_spec
#print axioms UFL.FrontListPrepare.asPrepared_eq
#print axioms UFL.GreedyExec.maximizers_nonempty
#print axioms UFL.GreedyExec.best_eq
#print axioms UFL.GreedyExec.free_eq
#print axioms UFL.GreedyExec.step_eq
#print axioms UFL.GreedyExec.orbit_eq
#print axioms UFL.GreedyExec.run_eq
#print axioms UFL.GreedyRat.near_eq
#print axioms UFL.GreedyRat.score_eq
#print axioms UFL.GreedyRat.comparison
#print axioms UFL.GreedyRat.improving
#print axioms UFL.Grid.retained_nonneg
#print axioms UFL.Grid.retained_mass
#print axioms UFL.Grid.normalized_row
#print axioms UFL.Grid.snapped_bounds
#print axioms UFL.Grid.relative_snap
#print axioms UFL.GridRounding.from_grid
#print axioms UFL.GridTrajectory.from_global_step
#print axioms UFL.InputEnvelope.rational_eval
#print axioms UFL.InputEnvelope.regret_eval
#print axioms UFL.InputEnvelope.price_bound
#print axioms UFL.InputEnvelope.round_bound
#print axioms UFL.InputEnvelope.uniform
#print axioms UFL.JointStep.mean_step
#print axioms UFL.JointStep.supported_step
#print axioms UFL.LPInterface.assignment_endpoint
#print axioms UFL.LPBridge.metric_oracle
#print axioms UFL.LPBridge.fractional_endpoint
#print axioms UFL.LPBridge.metric_ufl_integrality_gap
#print axioms UFL.LPDecoder.forbidden_certificate
#print axioms UFL.LPDecoder.decode
#print axioms UFL.LPDecoder.of_optimizer
#print axioms UFL.LPMatrix.unpack_pack
#print axioms UFL.LPMatrix.row_dot
#print axioms UFL.LPMatrix.vec_iff
#print axioms UFL.LPMatrix.no_ray
#print axioms UFL.LPMatrix.obj_dot
#print axioms UFL.LPInterface.weak_of_seed_cost
#print axioms UFL.LPInterface.weak
#print axioms UFL.LPInterface.endpoint
#print axioms UFL.LPMatrix.dot_unit
#print axioms UFL.LPMatrix.dot_neg
#print axioms UFL.LPMatrix.dot_sub
#print axioms UFL.LPMatrix.dot_demand
#print axioms UFL.LPMatrix.matrix_iff
#print axioms UFL.LPMatrix.zero_ray
#print axioms UFL.LPMatrix.allOpen_feasible
#print axioms UFL.LPMatrix.obj_eq
#print axioms UFL.LPSize.fits_of_bits
#print axioms UFL.LPSize.bits_of_fits
#print axioms UFL.LPSize.unit_height
#print axioms UFL.LPSize.coeff_height
#print axioms UFL.LPSize.rhs_height
#print axioms UFL.LPSize.input_count
#print axioms UFL.LPSize.tape_bound
#print axioms UFL.Ledger.mean_add
#print axioms UFL.Ledger.mean_sum
#print axioms UFL.Ledger.mean_scale
#print axioms UFL.Ledger.exists_supported_pair
#print axioms UFL.Ledger.joint_mean
#print axioms UFL.Ledger.select_bound
#print axioms UFL.Ledger.path_budget
#print axioms UFL.Ledger.terminal
#print axioms UFL.ListBitmap.equal_spec
#print axioms UFL.ListBitmap.member_spec
#print axioms UFL.ListBitmap.bitmap_spec
#print axioms UFL.ListBitmap.injective
#print axioms UFL.ListBitmap.from_list
#print axioms UFL.MaterializedFeed.run_eq
#print axioms UFL.MeasuredEndpoint.cost_and_operations
#print axioms UFL.MeasuredPolynomial.interpreted
#print axioms UFL.MeasuredPolynomial.endpoint
#print axioms UFL.MeasuredEndpoint.discharge_spec
#print axioms UFL.MeasuredEndpoint.program_spec
#print axioms UFL.MetricFeatures.pairDistance_eq
#print axioms UFL.MetricFeatures.customer_isometric
#print axioms UFL.MetricFeatures.connection_table
#print axioms UFL.MetricFeatures.customerValue_le
#print axioms UFL.MetricFeatures.rational_connection_table
#print axioms UFL.Nearest.prefix_exists
#print axioms UFL.Nearest.prefix_cheaper
#print axioms UFL.NumericSchedule.numbers
#print axioms UFL.Opening.sum_erased
#print axioms UFL.Opening.sum_changes
#print axioms UFL.Opening.weighted_martingale
#print axioms UFL.OptimalEndpoint.mem_costs
#print axioms UFL.OptimalEndpoint.nonempty
#print axioms UFL.OptimalEndpoint.optimum_le
#print axioms UFL.OptimalEndpoint.attained
#print axioms UFL.OptimalEndpoint.endpoint
#print axioms UFL.OptimalEndpoint.decimal_below
#print axioms UFL.OuterActual.core_constants
#print axioms UFL.OuterActual.commonPrepared
#print axioms UFL.OuterActual.common
#print axioms UFL.OuterActual.height_le_centralSize
#print axioms UFL.OuterActual.layout_le_centralSize
#print axioms UFL.OuterActual.prepared_spec
#print axioms UFL.OuterActual.correctPrepared
#print axioms UFL.OuterActual.correct
#print axioms UFL.OuterAssembly.collection_replay
#print axioms UFL.OuterAssembly.tape_access
#print axioms UFL.OuterAssembly.discharge_spec
#print axioms UFL.OuterAssembly.finish_spec
#print axioms UFL.OuterBitmap.zip_spec
#print axioms UFL.OuterBitmap.union
#print axioms UFL.OuterBitmap.intersect
#print axioms UFL.OuterBitmap.difference
#print axioms UFL.OuterBitmap.fold_ticks
#print axioms UFL.OuterBitmap.any_spec
#print axioms UFL.OuterBitmap.all_spec
#print axioms UFL.OuterBitmap.apart_spec
#print axioms UFL.OuterBitmap.rowMap_spec
#print axioms UFL.OuterBitmap.project_spec
#print axioms UFL.OuterBitmap.survivors_spec
#print axioms UFL.OuterBitmapAgreement.agrees
#print axioms UFL.OuterBitmapPipeline.unpack_mask
#print axioms UFL.OuterBitmapPipeline.full_sites
#print axioms UFL.OuterBitmapPipeline.ball_sites
#print axioms UFL.OuterBitmapPipeline.opened_eq
#print axioms UFL.OuterBitmapPipeline.correct
#print axioms UFL.OuterBitmapTerminal.pick_spec
#print axioms UFL.OuterBitmapTerminal.spec
#print axioms UFL.OuterChoice.ltKey_spec
#print axioms UFL.OuterChoice.leastBy_eq
#print axioms UFL.OuterChoice.leastBy_ticks
#print axioms UFL.OuterChoice.choose_spec
#print axioms UFL.OuterCost.each_eq
#print axioms UFL.OuterCost.cap_bound
#print axioms UFL.OuterCost.polynomial
#print axioms UFL.OuterEnumerate.clone_spec
#print axioms UFL.OuterEnumerate.advance_spec
#print axioms UFL.OuterEnumerate.emit_spec
#print axioms UFL.OuterEnumerate.position_range
#print axioms UFL.OuterEnumerate.mask_indices
#print axioms UFL.OuterFormulas.le_lower
#print axioms UFL.OuterGreedy.free_spec
#print axioms UFL.OuterGreedy.winners_spec
#print axioms UFL.OuterGreedy.step_spec
#print axioms UFL.OuterGreedy.run_spec
#print axioms UFL.OuterPolynomial.exact_eval
#print axioms UFL.OuterPolynomial.finish_mono
#print axioms UFL.OuterPolynomial.layout_mono
#print axioms UFL.OuterPolynomial.raw_bound
#print axioms UFL.OuterPolynomial.uniform
#print axioms UFL.OuterPrice.height_le
#print axioms UFL.OuterPrice.layout_le
#print axioms UFL.OuterPrice.binary_le
#print axioms UFL.OuterPrice.visits_le
#print axioms UFL.OuterPrice.store_batch
#print axioms UFL.OuterScan.loop_spec
#print axioms UFL.OuterScan.index_mem
#print axioms UFL.OuterScan.one_spec
#print axioms UFL.OuterScan.scan_spec
#print axioms UFL.OuterSetSlots.allSlots
#print axioms UFL.OuterSetSlots.someSlot
#print axioms UFL.OuterSetSlots.integralRow
#print axioms UFL.OuterSetSlots.ballRow
#print axioms UFL.OuterSetSlots.count_spec
#print axioms UFL.OuterSetSlots.cardinality
#print axioms UFL.OuterShared.fees_cost
#print axioms UFL.OuterShared.readout_spec
#print axioms UFL.OuterShared.stage_spec
#print axioms UFL.OuterTerminal.threshold_spec
#print axioms UFL.OuterTerminal.unserved_spec
#print axioms UFL.OuterTerminal.pack_spec
#print axioms UFL.OuterTerminal.opened_spec
#print axioms UFL.OuterUniformTransfer.uniform
#print axioms UFL.OuterWord.eval_spec
#print axioms UFL.OuterWord.test_spec
#print axioms UFL.OuterWord.fetch_spec
#print axioms UFL.PhaseSupplier.ordered_val
#print axioms UFL.PhaseSupplier.mem_ordered
#print axioms UFL.PhaseSupplier.ordered_length
#print axioms UFL.PhaseSupplier.track_spec
#print axioms UFL.PhaseSupplier.prep_spec
#print axioms UFL.Augment.physical_endpoint
#print axioms UFL.PhysicalCollections.slot_comparison
#print axioms UFL.PhysicalCollections.active_list_spec
#print axioms UFL.PhysicalCollections.retained_spec
#print axioms UFL.PhysicalCollections.track_cell
#print axioms UFL.PhysicalCollections.track_table_cost
#print axioms UFL.PhysicalColumn.length_mono
#print axioms UFL.PhysicalColumn.per_gate_mono
#print axioms UFL.PhysicalColumn.budget_mono
#print axioms UFL.PhysicalFees.feeChange_physical
#print axioms UFL.PhysicalFees.feeChange_row
#print axioms UFL.PhysicalFees.physical_fee_martingale
#print axioms UFL.PhysicalOperands.control_operands
#print axioms UFL.PhysicalOperands.objective_peak
#print axioms UFL.PhysicalOperands.reachable_peak
#print axioms UFL.PhysicalStep.erased_mem
#print axioms UFL.PhysicalStep.pivot_mass
#print axioms UFL.PhysicalStep.positive_same
#print axioms UFL.PhysicalStep.pivot_integral
#print axioms UFL.PhysicalStep.weighted_next
#print axioms UFL.PhysicalStep.backup_step
#print axioms UFL.PhysicalStoreBound.at_round
#print axioms UFL.PipelineMeter.active_spec
#print axioms UFL.PipelineMeter.augment_spec
#print axioms UFL.PipelineMeter.stages
#print axioms UFL.PipelineMeter.one_spec
#print axioms UFL.PipelineMeter.map_bound
#print axioms UFL.PipelineMeter.scan_spec
#print axioms UFL.PipelineMeter.budget_mono
#print axioms UFL.PipelineMeter.packing_spec
#print axioms UFL.PolynomialEnvelope.bounded
#print axioms UFL.Precision.exp_unit
#print axioms UFL.Precision.P_variable
#print axioms UFL.Precision.A_variable
#print axioms UFL.Precision.cast_expRat
#print axioms UFL.Precision.cast_pMoment
#print axioms UFL.Precision.cast_aRat
#print axioms UFL.Precision.clip_error
#print axioms UFL.Precision.power_error
#print axioms UFL.Precision.clock_approx
#print axioms UFL.PrepParams.parameters
#print axioms UFL.PrepParams.absorb
#print axioms UFL.Prepare.Data.card_bound
#print axioms UFL.Prepare.slot_bounds
#print axioms UFL.Prepare.exists_data
#print axioms UFL.PreparedSlotRows.single
#print axioms UFL.PreparedSlotRows.spec
#print axioms UFL.PreparingBitPolynomial.gate_eval
#print axioms UFL.PreparingBitPolynomial.rational_mono
#print axioms UFL.PreparingBitPolynomial.gate_mono
#print axioms UFL.PreparingBitPolynomial.phase_bound
#print axioms UFL.PreparingBitPolynomial.dense_phase
#print axioms UFL.PreparingMeter.copies_eq
#print axioms UFL.PreparingMeter.copies_le
#print axioms UFL.PreparingMeter.active_eq
#print axioms UFL.PreparingMeter.radius_spec
#print axioms UFL.PreparingMeter.radius_eq
#print axioms UFL.PreparingMeter.fields
#print axioms UFL.PreparingMeter.stored_spec
#print axioms UFL.PreparingMeter.prepare_spec
#print axioms UFL.ProgramClock.chosen_coefficients
#print axioms UFL.ProgramGeometry.group_eq
#print axioms UFL.ProgramGeometry.marginal
#print axioms UFL.ProgramGeometry.tracked_eq
#print axioms UFL.ProgramGeometry.distance_eq
#print axioms UFL.ProgramGeometry.surviving
#print axioms UFL.ProgramGlobal.round
#print axioms UFL.ProgramPath.finish
#print axioms UFL.ProgramStep.run_ext
#print axioms UFL.ProgramStep.direct_step
#print axioms UFL.ProxyDeviation.fees
#print axioms UFL.ProxyDeviation.error
#print axioms UFL.RatHeight.zero_b
#print axioms UFL.RatHeight.one_b
#print axioms UFL.RatHeight.neg_fits
#print axioms UFL.RatHeight.inv_fits
#print axioms UFL.RatHeight.div_fits
#print axioms UFL.RatHeight.sum_fits
#print axioms UFL.RatHeight.pow_fits
#print axioms UFL.RatHeight.nat_fits
#print axioms UFL.RatHeight.factorial_fits
#print axioms UFL.RationalGraph.table_values
#print axioms UFL.RationalPrimitives.neg_fits
#print axioms UFL.RationalPrimitives.subtraction
#print axioms UFL.RationalPrimitives.comparison
#print axioms UFL.RationalPrimitives.division
#print axioms UFL.RationalProblem.induced_triangle
#print axioms UFL.RationalProblem.coords
#print axioms UFL.RationalProblem.cost_eq
#print axioms UFL.RationalRun.table_apply
#print axioms UFL.RationalSetupCost.times_cost
#print axioms UFL.RationalSetupCost.threshold_spec
#print axioms UFL.RationalSetupCost.keep_spec
#print axioms UFL.RationalSetupCost.visit_spec
#print axioms UFL.RationalSetupCost.row_leaves
#print axioms UFL.RationalSetupCost.customer_batch
#print axioms UFL.RationalSetupCost.cap_spec
#print axioms UFL.RationalSetupCost.row_data_spec
#print axioms UFL.RationalSetupCost.prepared_source
#print axioms UFL.RationalSetupCost.prepared_tree_eq
#print axioms UFL.RationalSetupCost.prepared_evaluation
#print axioms UFL.RationalSetupCost.prepared_score_spec
#print axioms UFL.RationalSetupCost.scalar_ops
#print axioms UFL.RationalSetupCost.scalar_height
#print axioms UFL.RationalSetupCost.scalar_execution
#print axioms UFL.RationalSetupCost.cached_scalar_fields
#print axioms UFL.RationalStorage.width
#print axioms UFL.RationalStorage.recover
#print axioms UFL.RationalStorage.faithful
#print axioms UFL.RationalWork.Fields.pack_eq
#print axioms UFL.RationalTreeCost.strict_fits
#print axioms UFL.RationalTreeCost.primitive
#print axioms UFL.RationalTreeCost.join_cost
#print axioms UFL.RationalTreeCost.node_value
#print axioms UFL.RationalTreeCost.execute_cost
#print axioms UFL.RationalTreeCost.visit_count
#print axioms UFL.RationalTreeCost.tree_charge
#print axioms UFL.RationalTreeCost.objective
#print axioms UFL.RationalWork.signed_reduce
#print axioms UFL.RationalWork.product_small
#print axioms UFL.RationalWork.denominator
#print axioms UFL.RationalWork.multiply
#print axioms UFL.RationalWork.cross_spec
#print axioms UFL.RationalWork.addition
#print axioms UFL.EndToEnd.feasible_vector
#print axioms UFL.EndToEnd.input_spec
#print axioms UFL.EndToEnd.endpoint_of_rounding
#print axioms UFL.RawBinaryProbe.from_operands
#print axioms UFL.RawBinaryProbe.reachable
#print axioms UFL.RawRecord.fits
#print axioms UFL.RawRecord.read_cost
#print axioms UFL.RawRecord.read_record
#print axioms UFL.RawRoundCost.inputs
#print axioms UFL.RawRoundCost.measured_eq
#print axioms UFL.RawRoundCost.operands
#print axioms UFL.RawValidity.scan_spec
#print axioms UFL.RawValidity.every_spec
#print axioms UFL.RawValidity.bounds
#print axioms UFL.RawValidity.checkAt_spec
#print axioms UFL.RawValidity.check_spec
#print axioms UFL.RealizedEnvelope.dense
#print axioms UFL.RealizedRounding.end_to_end
#print axioms UFL.RegretBinaryExpr.sumList_value
#print axioms UFL.RegretBinaryExpr.sumList_size
#print axioms UFL.RegretBinaryExpr.sum_value
#print axioms UFL.RegretBinaryExpr.sum_size
#print axioms UFL.RegretBinaryExpr.sumList_leaves
#print axioms UFL.RegretBinaryExpr.sum_leaves
#print axioms UFL.RegretBinaryExpr.scan_spec
#print axioms UFL.RegretBinaryFinal.fraction_spec
#print axioms UFL.RegretBinaryFinal.cost_spec
#print axioms UFL.RegretBinaryFinal.costLeaves
#print axioms UFL.RegretBinaryMax.larger_spec
#print axioms UFL.RegretBinaryMax.run_spec
#print axioms UFL.RegretBinaryNat.add_spec
#print axioms UFL.RegretBinaryNat.sub_spec
#print axioms UFL.RegretBinaryNat.room
#print axioms UFL.RegretBinaryNat.cell_spec
#print axioms UFL.RegretBinaryNat.advance_spec
#print axioms UFL.RegretBinaryRun.sumCap
#print axioms UFL.RegretBinaryRun.loop_spec
#print axioms UFL.RegretBinarySolve.solve_spec
#print axioms UFL.RegretBinaryStage.flag_spec
#print axioms UFL.RegretBinaryStage.initial_spec
#print axioms UFL.RegretBinaryStage.admission_spec
#print axioms UFL.RegretBinaryStage.row_spec
#print axioms UFL.RegretBinaryStage.col_value
#print axioms UFL.RegretBinaryStage.site_spec
#print axioms UFL.Regret.counter_height
#print axioms UFL.Regret.integral_bits
#print axioms UFL.Regret.solve_bits
#print axioms UFL.Regret.cost_prefix
#print axioms UFL.Regret.budget_prefix
#print axioms UFL.Regret.weight_prefix
#print axioms UFL.Regret.binary_comparator
#print axioms UFL.Regret.extract_feasible
#print axioms UFL.Regret.candidate_feasible
#print axioms UFL.Regret.raw_nonneg
#print axioms UFL.Regret.single_energy
#print axioms UFL.Regret.repair_fee
#print axioms UFL.Regret.compare_candidate
#print axioms UFL.Regret.coordinate_square
#print axioms UFL.Regret.telescope
#print axioms UFL.Regret.coordinate_cap
#print axioms UFL.Regret.schedule
#print axioms UFL.Regret.matrixStore_get
#print axioms UFL.Regret.fraction_ext
#print axioms UFL.Regret.hit_spec
#print axioms UFL.Regret.baseTable_spec
#print axioms UFL.Regret.maxPass_spec
#print axioms UFL.Regret.extractMeter_spec
#print axioms UFL.Regret.tally_spec
#print axioms UFL.Regret.evalMeter_spec
#print axioms UFL.Regret.horizon_polynomial
#print axioms UFL.Regret.input_budget_bits
#print axioms UFL.Regret.score_bits
#print axioms UFL.Regret.extract_bits
#print axioms UFL.Regret.cost_bits
#print axioms UFL.Regret.integral_feasible
#print axioms UFL.Regret.integral_fraction_cost
#print axioms UFL.Regret.int_move_cost
#print axioms UFL.Regret.individual_min
#print axioms UFL.Regret.pair_le
#print axioms UFL.Regret.budget_bound
#print axioms UFL.Regret.baseline_cost
#print axioms UFL.Regret.comparator_ok
#print axioms UFL.Regret.solve_spec
#print axioms UFL.Regret.fromRaw_spec
#print axioms UFL.Regret.price_identity
#print axioms UFL.Regret.least_score
#print axioms UFL.Regret.one_round
#print axioms UFL.Regret.raw_update
#print axioms UFL.Regret.total
#print axioms UFL.RegretPorts.prependWord_spec
#print axioms UFL.RegretPorts.writeList_spec
#print axioms UFL.Regret.cache_apply
#print axioms UFL.Regret.arcs_nonempty
#print axioms UFL.Regret.bit_le
#print axioms UFL.Regret.dest_spec
#print axioms UFL.Regret.y_le
#print axioms UFL.Regret.loop_succ
#print axioms UFL.Regret.run_eq_runTR
#print axioms UFL.Regret.count_inv
#print axioms UFL.Regret.repaired_bounds
#print axioms UFL.Regret.expensive_zero
#print axioms UFL.Regret.scan_spec
#print axioms UFL.Regret.minScan_spec
#print axioms UFL.Regret.rowScan_spec
#print axioms UFL.Regret.firstScan_spec
#print axioms UFL.Regret.prepareMeter_spec
#print axioms UFL.Regret.siteMeter_spec
#print axioms UFL.Regret.counts_ext
#print axioms UFL.Regret.meterUpdate_spec
#print axioms UFL.Regret.meterStep_spec
#print axioms UFL.Regret.meterLoop_spec
#print axioms UFL.Regret.measuredSolve_spec
#print axioms UFL.Regret.arraySolve_eq
#print axioms UFL.Regret.solve_eq_arraySolve
#print axioms UFL.DeRand.mixed_moment
#print axioms UFL.DeRand.fast_row_exact
#print axioms UFL.DeRand.fast_stage_exact
#print axioms UFL.DeRand.greedyBy_eq
#print axioms UFL.DeRand.fast_input_value
#print axioms UFL.DeRand.best_input_correct
#print axioms UFL.DeRand.resolve_fast_correct
#print axioms UFL.DeRand.greedy_score_calls
#print axioms UFL.RunAccuracy.retain_error
#print axioms UFL.RunAccuracy.full_budget
#print axioms UFL.RunBitBudget.scheduled_height
#print axioms UFL.RunBitBudget.score_compare
#print axioms UFL.RunPath.active_bound
#print axioms UFL.RunPath.physical_drift_bound
#print axioms UFL.RunBudget.allowance_mono
#print axioms UFL.RunBudget.step_arithmetic
#print axioms UFL.RunBudget.merge_split_bound
#print axioms UFL.RunBudget.execute_state
#print axioms UFL.RunBudget.original_state
#print axioms UFL.RunBudget.execution_bound
#print axioms UFL.RunBudget.scheduled_work
#print axioms UFL.RunBudget.pair_table_cells
#print axioms UFL.RunBudget.charged_total
#print axioms UFL.RunCache.table_eq
#print axioms UFL.RunCache.sorted_index_eq
#print axioms UFL.RunCache.pair_table_eq
#print axioms UFL.RunCache.enum_mem
#print axioms UFL.RunCache.cached_q_eq
#print axioms UFL.RunCache.cached_data_eq
#print axioms UFL.RunCache.advance_with_eq
#print axioms UFL.RunCache.view_freeze
#print axioms UFL.RunCache.frozen_go_eq
#print axioms UFL.RunCache.frozen_loop_eq_tr
#print axioms UFL.RunCache.frozen_eq
#print axioms UFL.RunCache.run_cached_eq
#print axioms UFL.RunCost.step_eq
#print axioms UFL.RunCounts.contest_spec
#print axioms UFL.RunCounts.scan_spec
#print axioms UFL.RunCounts.bit_scan_spec
#print axioms UFL.RunCounts.choice_calls
#print axioms UFL.RunCounts.sites_length
#print axioms UFL.RunCounts.score_measure
#print axioms UFL.RunCounts.active_cap
#print axioms UFL.RunCounts.tracked_cap
#print axioms UFL.RunCounts.active_score_calls
#print axioms UFL.RunCounts.run_score_calls
#print axioms UFL.RunCounts.overlay_spec
#print axioms UFL.RunCounts.table_cells
#print axioms UFL.RunHeights.pair_fits
#print axioms UFL.RunHeights.advance_caps
#print axioms UFL.RunHeights.run_caps
#print axioms UFL.RunHeights.start_run_caps
#print axioms UFL.RunHeights.marginal_mono
#print axioms UFL.RunHeights.graph_fits
#print axioms UFL.RunHeights.data_bounded
#print axioms UFL.RunHeights.score_fits
#print axioms UFL.RunHeights.remaining_fits
#print axioms UFL.RunHeights.prefix_score
#print axioms UFL.RunPath.global_step
#print axioms UFL.RunState.advance_inv
#print axioms UFL.RunState.inv_start
#print axioms UFL.Scalar.root_bracket
#print axioms UFL.Scalar.connection_identity
#print axioms UFL.Scalar.rational_scale
#print axioms UFL.Scalar.exp_neg_lower
#print axioms UFL.Scalar.exp_neg_upper
#print axioms UFL.Scalar.endpoints
#print axioms UFL.ScalarProgram.gate_fits
#print axioms UFL.ScalarProgram.bounded
#print axioms UFL.ScalarProgram.execute_cost
#print axioms UFL.ScalarProgram.simulation
#print axioms UFL.ScaleGrid.candidate_count
#print axioms UFL.ScaleGrid.covers
#print axioms UFL.ScaleGrid.select_best
#print axioms UFL.ScaleGrid.scan_min
#print axioms UFL.ScheduleExample.fast
#print axioms UFL.ScheduleExample.one_site
#print axioms UFL.ScheduleIndex.binaryCover_le
#print axioms UFL.ScheduleIndex.cover_minimal
#print axioms UFL.ScheduleIndex.coverExp_binary
#print axioms UFL.ScheduleReal.bern_lower
#print axioms UFL.ScheduleReal.one_block
#print axioms UFL.ScheduleReal.tail
#print axioms UFL.ScheduleReal.error_budget_sharp
#print axioms UFL.ScheduleReal.error_budget
#print axioms UFL.ScoreBits.fits_mono
#print axioms UFL.ScoreBits.fits_zero
#print axioms UFL.ScoreBits.fits_one
#print axioms UFL.ScoreBits.mul_fits
#print axioms UFL.ScoreBits.add_fits
#print axioms UFL.ScoreBits.sub_fits
#print axioms UFL.ScoreBits.linear_fits
#print axioms UFL.ScoreBits.diagonal_fits
#print axioms UFL.ScoreBits.row_fits
#print axioms UFL.ScoreBits.rows_fits
#print axioms UFL.ScoreBits.stage_fits
#print axioms UFL.ScoreBits.set_fits
#print axioms UFL.ScoreBits.from_fraction
#print axioms UFL.ScoreBits.taper_survival_fits
#print axioms UFL.ScoreOperands.all_mono
#print axioms UFL.ScoreOperands.all_value
#print axioms UFL.ScoreOperands.all_nodes
#print axioms UFL.ScoreOperands.lin_tree_eval
#print axioms UFL.ScoreOperands.diag_tree_eval
#print axioms UFL.ScoreOperands.row_tree_eval
#print axioms UFL.ScoreOperands.rows_tree_eval
#print axioms UFL.ScoreOperands.stage_tree_eval
#print axioms UFL.ScoreOperands.lin_leaves
#print axioms UFL.ScoreOperands.diag_leaves
#print axioms UFL.ScoreOperands.row_leaves
#print axioms UFL.ScoreOperands.stage_operands
#print axioms UFL.ScoreTape.refilled
#print axioms UFL.ScoreTape.lookup_count
#print axioms UFL.ScoreTape.linear_eq
#print axioms UFL.ScoreTape.diagonal_eq
#print axioms UFL.ScoreTape.batch_eq
#print axioms UFL.ScoreTape.source_eq
#print axioms UFL.ScoreTape.finite
#print axioms UFL.ScoreWork.pivot_step_spec
#print axioms UFL.ScoreWork.pivots_spec
#print axioms UFL.ScoreWork.trial_spec
#print axioms UFL.ScoreWork.choice_spec
#print axioms UFL.SetGreedy.free_mem
#print axioms UFL.SetGreedy.free_cost
#print axioms UFL.SetGreedy.free_nearer
#print axioms UFL.SetGreedy.free_seed_bound
#print axioms UFL.SetGreedy.best_ge
#print axioms UFL.SetGreedy.all_caps
#print axioms UFL.SetGreedy.stop_at_m
#print axioms UFL.SetGreedy.endpoint
#print axioms UFL.SetGreedy.endpoint_from_seed
#print axioms UFL.SignedBinary.natural_sum
#print axioms UFL.SignedBinary.difference_int
#print axioms UFL.SignedBinary.signed_add
#print axioms UFL.SignedBinary.signed_mul
#print axioms UFL.SlotBitmap.serial_spec
#print axioms UFL.SlotBitmap.identifiers_spec
#print axioms UFL.SlotBitmap.split_spec
#print axioms UFL.SlotBitmap.shape
#print axioms UFL.SlotBitmap.flattened
#print axioms UFL.SlotBitmap.convert_spec
#print axioms UFL.SlotKernels.probe_spec
#print axioms UFL.SlotKernels.unique_spec
#print axioms UFL.SlotKernels.sorted_insert_spec
#print axioms UFL.SlotKernels.sort_spec
#print axioms UFL.SlotKernels.represented_sort
#print axioms UFL.SlotKernels.image_rep
#print axioms UFL.SlotKernels.union_rep
#print axioms UFL.SlotKernels.fetch_spec
#print axioms UFL.StageBudget.survival_fits
#print axioms UFL.StageBudget.concrete_score
#print axioms UFL.StageBudget.retention_operand
#print axioms UFL.StageBudget.retained_spec
#print axioms UFL.StageBudget.conditional_vector_fits
#print axioms UFL.StageBudget.all_column_trials
#print axioms UFL.StepCounts.lin_spec
#print axioms UFL.StepCounts.diag_spec
#print axioms UFL.StepCounts.row_spec
#print axioms UFL.StepCounts.rows_spec
#print axioms UFL.StepCounts.stage_spec
#print axioms UFL.StepCounts.best_score_calls
#print axioms UFL.StepCounts.score_ops_uniform
#print axioms UFL.StepCounts.column_visits_bound
#print axioms UFL.StreamSolver.from_table
#print axioms UFL.StreamSolver.endpoint
#print axioms UFL.SupportedCopy.bern_supported
#print axioms UFL.SupportedCopy.extend_row
#print axioms UFL.SupportedCopy.support_rules
#print axioms UFL.SupportedCopy.survivors_sum
#print axioms UFL.SupportedCopy.feeChange_slots
#print axioms UFL.TableDecode.row_spec
#print axioms UFL.TableDecode.multiple_spec
#print axioms UFL.TableDecode.header
#print axioms UFL.TableDecode.original
#print axioms UFL.TableStream.parse_record
#print axioms UFL.TableStream.chunk_length
#print axioms UFL.TableStream.dim_correct
#print axioms UFL.TableStream.row_length
#print axioms UFL.TableStream.lengths
#print axioms UFL.TableStream.comparable
#print axioms UFL.TableStream.read_chunk
#print axioms UFL.TapePivots.pair_spec
#print axioms UFL.TapePivots.search_spec
#print axioms UFL.CachedReadTrace.encoded_length
#print axioms UFL.CachedReadTrace.address_spec
#print axioms UFL.CachedReadTrace.reads
#print axioms UFL.TapedBits.dup_cost
#print axioms UFL.TapedBits.step_spec
#print axioms UFL.TapedBits.run
#print axioms UFL.TapedChooser.choice
#print axioms UFL.TapedChooser.ticks_mono
#print axioms UFL.TaperBits.selected_valid
#print axioms UFL.TaperBits.solve_sound
#print axioms UFL.TaperBits.classify_size
#print axioms UFL.TaperBits.line_cap
#print axioms UFL.TaperBits.knot_cap
#print axioms UFL.TaperBits.proposal_cap
#print axioms UFL.TaperBits.clip_operands
#print axioms UFL.TaperBits.sum_bound
#print axioms UFL.TaperBits.column_operands
#print axioms UFL.TaperBits.comparison_cap
#print axioms UFL.TaperBits.selection_size
#print axioms UFL.TaperHeight.upper_fits
#print axioms UFL.TaperHeight.break_fits
#print axioms UFL.TaperHeight.midpoint_fits
#print axioms UFL.TaperHeight.partition_products
#print axioms UFL.TaperHeight.coef_fits
#print axioms UFL.TaperHeight.slope_fits
#print axioms UFL.TaperHeight.candidate_fits
#print axioms UFL.TaperHeight.inverse_fits
#print axioms UFL.TaperHeight.colocated_fits
#print axioms UFL.TaperHeight.marginal_fits
#print axioms UFL.TaperHeight.root_test_fits
#print axioms UFL.TaperHeight.complete_root_bits
#print axioms UFL.TaperHeight.output_fits
#print axioms UFL.TaperHeight.comparison_products
#print axioms UFL.TaperProgram.total_value
#print axioms UFL.TaperProgram.total_full
#print axioms UFL.TaperProgram.coeff_values
#print axioms UFL.TaperProgram.knot_values
#print axioms UFL.TaperProgram.root_value
#print axioms UFL.TaperProgram.candidate_values
#print axioms UFL.TaperProgram.marginal_value
#print axioms UFL.TaperProgram.mass_value
#print axioms UFL.TaperProgram.accepted_value
#print axioms UFL.TaperProgram.best_value
#print axioms UFL.TaperProgram.search_value
#print axioms UFL.TaperScan.knots_mem
#print axioms UFL.TaperScan.trials_mem
#print axioms UFL.TaperScan.run_eq
#print axioms UFL.TaperScan.visits
#print axioms UFL.TaperScan.full_correct
#print axioms UFL.TaperScan.column_eq
#print axioms UFL.TaperScan.certified_column
#print axioms UFL.TaperScan.coeff_eval_spec
#print axioms UFL.TaperScan.measured_pair_spec
#print axioms UFL.TaperScan.measured_filter_spec
#print axioms UFL.TaperScan.counted_scan
#print axioms UFL.Terminal.union_fibers
#print axioms UFL.Terminal.disjoint_fibers
#print axioms UFL.Terminal.weights_sum
#print axioms UFL.Terminal.full_weight
#print axioms UFL.Terminal.cover_mass
#print axioms UFL.Terminal.complete
#print axioms UFL.TerminalMeter.ball_value
#print axioms UFL.TerminalMeter.ball_ticks
#print axioms UFL.TerminalMeter.table_at
#print axioms UFL.TerminalMeter.table_ne
#print axioms UFL.TerminalMeter.opened_spec
#print axioms UFL.TerminalSeedCertificate.weak
#print axioms UFL.UniformBudget.eval_polyComplexityScale
#print axioms UFL.UniformBudget.eval_polyComplexitySideBound
#print axioms UFL.UniformBudget.eval_polyComplexityHorizonBound
#print axioms UFL.UniformBudget.eval_polyComplexityStepBound
#print axioms UFL.UniformBudget.eval_polyComplexityRoundBound
#print axioms UFL.UniformBudget.eval_polyPrepParamsInverse
#print axioms UFL.UniformBudget.eval_polyNumericScheduleDegree
#print axioms UFL.UniformBudget.eval_polyTaperHeightBreakBits
#print axioms UFL.UniformBudget.eval_polyTaperHeightCandidateBits
#print axioms UFL.UniformBudget.eval_polyTaperHeightMarginalBits
#print axioms UFL.UniformBudget.eval_polyClockBitsTermBits
#print axioms UFL.UniformBudget.eval_polyClockBitsSeriesBits
#print axioms UFL.UniformBudget.eval_polyClockBitsCoeffBits
#print axioms UFL.UniformBudget.eval_polyScoreBitsRowBits
#print axioms UFL.UniformBudget.eval_polyRunHeightsClkBits
#print axioms UFL.UniformBudget.eval_polyRunHeightsInitialBits
#print axioms UFL.UniformBudget.eval_polyRunHeightsFieldBits
#print axioms UFL.UniformBudget.eval_polyRunHeightsScoreBits
#print axioms UFL.UniformBudget.eval_polyRunBitBudgetGridUpper
#print axioms UFL.UniformBudget.eval_polyRunBitBudgetTotalSlots
#print axioms UFL.UniformBudget.eval_polyRunBitBudgetRawBits
#print axioms UFL.UniformBudget.eval_polyRunBitBudgetMaximumHeight
#print axioms UFL.UniformBudget.eval_polyStepCountsScoreCost
#print axioms UFL.UniformBudget.eval_polyTaperScanScanCost
#print axioms UFL.UniformBudget.eval_polyRunBudgetSortAllowance
#print axioms UFL.UniformBudget.eval_polyRunBudgetTableAllowance
#print axioms UFL.UniformBudget.eval_polyRunBudgetScoreAllowance
#print axioms UFL.UniformBudget.eval_polyRunBudgetSetupAllowance
#print axioms UFL.UniformBudget.eval_polyRunBudgetRoundBoundOps
#print axioms UFL.UniformBudget.eval_polyRunBudgetGridCap
#print axioms UFL.UniformBudget.eval_polyRunBudgetScheduleWork
#print axioms UFL.UniformBudget.eval_polyRunBudgetStartupAllowance
#print axioms UFL.UniformBudget.eval_polyRegretScale
#print axioms UFL.UniformBudget.eval_polyRegretCharge
#print axioms UFL.UniformBudget.eval_polyRegretPrecision
#print axioms UFL.UniformBudget.eval_polyRegretCap
#print axioms UFL.UniformBudget.eval_polyRegretHorizon
#print axioms UFL.UniformBudget.uniform
#print axioms UFL.WordStore.double_spec
#print axioms UFL.WordStore.decode_length
#print axioms UFL.WordStore.decode_cells
#print axioms UFL.WordStore.prepare_spec
#print axioms UFL.WordStore.binary_execution_bound
#print axioms UFL.WordEnvelope.lift
#print axioms UFL.WordEnvelope.for_table
#print axioms UFL.WordStore.cut_prepend
#print axioms UFL.WordStore.emit_spec
#print axioms UFL.WordStore.copy_spec
#print axioms UFL.WordStore.prepend_length
#print axioms UFL.WordStore.access_at
#print axioms UFL.WordStore.wire_bound
#print axioms UFL.WordStore.wire_append_length
#print axioms UFL.WordStore.access_bound
#print axioms UFL.WordStore.execution_bound
#print axioms UFL.WordStore.cursor_eq
#print axioms UFL.WordStore.legal_exists
#print axioms UFL.BoundaryMeter.Work.comp
#print axioms UFL.BoundaryMeter.Work.retarget
#print axioms UFL.BoundaryMeter.observe_spec
