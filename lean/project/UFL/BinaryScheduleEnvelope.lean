import UFL.BinaryCircuit
import UFL.BinaryNatural
import UFL.BinaryInterpret
import UFL.RealizedRounding
import UFL.RawRoundCost
import UFL.InputEnvelope

namespace UFL.BinaryScheduleEnvelope
open UFL.CostCircuit UFL.BinaryCircuit UFL.PolynomialEnvelope UFL.UniformBudget UFL.DensePipeline

def resources (m n D U T b : R) [Algebra R] : R :=
  Algebra.plus (realizedRoundingBinaryBudget m n D U T b) (realizedRoundingVisitBudget m n D T)

def top : Form :=
  let m := Form.facilities
  let n := Form.customers
  let U := polyPrepParamsInverse m
  let D := polyRunBudgetGridCap m U
  let T := polyComplexityRoundBound m U
  let b := polyRunBitBudgetRawBits m U (3*(1000*(m+1))+3*(1000*(m+1))+Form.bits)
  resources m n D U T b

theorem for_table {m n : ℕ} (t : Table m n) (h : n=0 ∨ 0 < m) :
    let L := DenseSize.size t
    let U := PrepParams.inverse m
    let D := Complexity.grid m U
    let T := Complexity.rounds m U
    let b := RawRoundCost.width m L
    RealizedRounding.binaryBudget m n D U T b+RealizedRounding.visitBudget m n D T ≤
      top.weight*(L+1)^top.degree := by
  let L := DenseSize.size t
  let F := Form.facilities
  let us := polyPrepParamsInverse F
  let estM : Estimate m n L := ⟨m,F,le_rfl⟩
  let estN : Estimate m n L := ⟨n,.customers,le_rfl⟩
  let U := PrepParams.inverse m
  let estU : Estimate m n L := ⟨U,us,le_rfl⟩
  let estD : Estimate m n L := ⟨Complexity.grid m U,polyRunBudgetGridCap F us,Complexity.grid_polynomial m U⟩
  let estT : Estimate m n L := ⟨Complexity.rounds m U,polyComplexityRoundBound F us,Complexity.rounds_polynomial m U⟩
  let estB : Estimate m n L := ⟨RawRoundCost.width m L,
    polyRunBitBudgetRawBits F us (3*(1000*(F+1))+3*(1000*(F+1))+Form.bits),le_rfl⟩
  obtain ⟨hm,hn,_,_⟩ := DenseSize.covers t h
  have a := (realizedRoundingBinaryBudget estM estN estD estU estT estB).sound
  have c := (realizedRoundingVisitBudget estM estN estD estT).sound
  rw [BinaryInterpret.realizedRoundingBinaryBudget_value,BinaryNatural.realizedRoundingBinaryBudget_nat,
    BinaryInterpret.realizedRoundingBinaryBudget_expression] at a
  rw [BinaryInterpret.realizedRoundingVisitBudget_value,BinaryNatural.realizedRoundingVisitBudget_nat,
    BinaryInterpret.realizedRoundingVisitBudget_expression] at c
  exact (Nat.add_le_add a c).trans (bounded top m n L L hm hn le_rfl)

#print axioms for_table
end UFL.BinaryScheduleEnvelope
