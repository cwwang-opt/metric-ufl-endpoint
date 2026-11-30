import UFL.BinaryPreparing
import UFL.InputEnvelope

namespace UFL.PreparingBitPolynomial
open UFL.PolynomialEnvelope UFL.UniformBudget

def gate (w : Form) := InputEnvelope.rational (w+1)+InputEnvelope.rational (w+2)+16*(w+3)

theorem gate_eval (w : Form) (m n b : ℕ) :
    (gate w).eval m n b=ScalarProgram.perGate (w.eval m n b) := rfl

theorem rational_mono {a b : ℕ} (h : a ≤ b) : RationalWork.allowance a ≤ RationalWork.allowance b := by
  unfold RationalWork.allowance BinaryNormalize.allowance BinaryWork.pairCost BinaryWork.passCost; gcongr

theorem gate_mono {a b : ℕ} (h : a ≤ b) : ScalarProgram.perGate a ≤ ScalarProgram.perGate b := by
  unfold ScalarProgram.perGate
  exact Nat.add_le_add (Nat.add_le_add (rational_mono (by omega)) (rational_mono (by omega)))
    (Nat.mul_le_mul_left _ (by omega))

def copyShape (H : Form) :=
  16*gate H+InputEnvelope.rational (H+1)+(H+1)*InputEnvelope.pass (H+1)+2*(H+2)

def phase (m n y c : Form) :=
  let U := polyPrepParamsInverse m
  let D := polyRunBudgetGridCap m U
  let W := 11*(y+(U+1)+(D+1)+(m+1)+1)
  let L := InputEnvelope.rational (c+1)+1
  m*copyShape W + m*D+n*(D*((m*D)*L))+n*(D*L+1)

theorem phase_bound (m n b : ℕ) (y c : Form) :
    BinaryPreparing.allowance m n (y.eval m n b) (c.eval m n b) ≤ 
      (phase .facilities .customers y c).eval m n b := by
  let Y := y.eval m n b
  let U := PrepParams.inverse m
  let D := ExecPipeline.gridSize m
  let G := RunBudget.gridCap m U
  let W := 11*(Y+(U+1)+(G+1)+(m+1)+1)
  let H := BinaryCopy.fieldWidth m Y
  let L := RationalWork.allowance (c.eval m n b+1)+1
  have hd : D ≤ G := Complexity.grid_polynomial m U
  have hw : H ≤ W := by
    have hu := Nat.log2_le_self U
    have hg := (Nat.log2_le_self D).trans hd
    have hm := Nat.log2_le_self m
    change 11*(Y+(U.log2+1)+(D.log2+1)+(m.log2+1)+1) ≤ W
    dsimp [W]; omega
  have hpass : BinaryWork.passCost (H+1) ≤ BinaryWork.passCost (W+1) := by
    unfold BinaryWork.passCost; omega
  have hcopy : BinaryCopy.charge m Y ≤ 16*ScalarProgram.perGate W+RationalWork.allowance (W+1)+
      (W+1)*BinaryWork.passCost (W+1)+2*(W+2) := by
    change 16*ScalarProgram.perGate H+RationalWork.allowance (H+1)+
      (H+1)*BinaryWork.passCost (H+1)+2*(H+2) ≤ _
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (gate_mono hw))
      (rational_mono (by omega))) (Nat.mul_le_mul (by omega) hpass)) (Nat.mul_le_mul_left _ (by omega))
  change m*BinaryCopy.charge m Y+m*D+n*(D*((m*D)*L))+n*(D*L+1) ≤ 
    m*(16*ScalarProgram.perGate W+RationalWork.allowance (W+1)+
      (W+1)*BinaryWork.passCost (W+1)+2*(W+2))+m*G+n*(G*((m*G)*L))+n*(G*L+1)
  gcongr

def fractionBits (m n : Form) := 2*(polyRegretHorizon m n+1)

theorem dense_phase : ∃ C k : ℕ, ∀ m n b s : ℕ, m ≤ s → n ≤ s → b ≤ s →
    BinaryPreparing.allowance m n (Regret.outputBits m n) b ≤ C*(s+1)^k := by
  let y := fractionBits .facilities .customers
  let F := phase .facilities .customers y .bits
  refine ⟨F.weight,F.degree,?_⟩
  intro m n b s hm hn hb
  have h := phase_bound m n b y .bits
  have hy : Regret.outputBits m n ≤ y.eval m n b := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log2_le_self _) 1)
  have H : BinaryCopy.fieldWidth m (Regret.outputBits m n) ≤ BinaryCopy.fieldWidth m (y.eval m n b) := by
    unfold BinaryCopy.fieldWidth BinaryCopy.basis; omega
  have Cb : BinaryCopy.charge m (Regret.outputBits m n) ≤ BinaryCopy.charge m (y.eval m n b) := by
    unfold BinaryCopy.charge
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 (gate_mono H))
      (rational_mono (by omega))) (Nat.mul_le_mul (by omega) (by unfold BinaryWork.passCost; omega)))
      (Nat.mul_le_mul_left 2 (by omega))
  apply le_trans _ (h.trans (bounded F m n b s hm hn hb))
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left m Cb) _) _) _

end UFL.PreparingBitPolynomial
