import UFL.CentralRealized
import UFL.BinaryScheduleEnvelope

namespace UFL.CentralPolynomial
open UFL.PolynomialEnvelope UFL.CostCircuit UFL.BinaryCircuit UFL.UniformBudget UFL.DensePipeline

def graphLength (N : Form) :=
  let K := 2*N+2
  let knot := 5*(N+1)
  let root := 20+(N+1)*(100*(knot+4))
  let trial := knot+root
  let mass := 1+N*(trial+16)
  let tested := 2*trial+2*mass+15
  (1+(K+K*K)*(tested+1))+32*(N+1)+31

def extra (N J u : Form) :=
  let b := 2*u+1
  let W := 2*(b+1)+1
  let ticks := N*(3*N+3)+1+(4*(N*(W+1))+2*W+1)
  let keys := 2*N+J*(13*N+10)+2
  let price := (keys+1)*ticks
  let bran := 2*(N*(2*(b+1)+1+1))+2*((N+1)*ticks)+2*price
  let all := N*(2*price)+N*bran
  let tracks := (2*(4*N)+1)*(J*(N^2+N*(2*N)))
  let K := 2*N+2
  let C := K+K*K
  let gaps := 3*N+2*(K*K*N)+C*N+N+1
  let lists := 3*N+3*K+3*(K*K)+2*(K+K*K)
  let L := graphLength N
  let get := N^2+2*N+1
  let one := (2*L+lists+(gaps+4*N+3)*get)+L*get
  all+tracks+N*(N*one)

theorem extra_eval (m n l : ℕ) (N J u : Form) :
    (extra N J u).eval m n l=CentralAudit.supplement (N.eval m n l) (J.eval m n l) (u.eval m n l) := by rfl

theorem form_mono (x : Form) {a b c A B C : ℕ} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    x.eval a b c ≤ x.eval A B C := by
  induction x with
  | facilities => exact ha
  | customers => exact hb
  | bits => exact hc
  | lit _ => exact le_rfl
  | plus _ _ h k => exact Nat.add_le_add h k
  | times _ _ h k => exact Nat.mul_le_mul h k
  | power _ j h => exact Nat.pow_le_pow_left h j

theorem extra_mono {a b c A B C : ℕ} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    CentralAudit.supplement a b c ≤ CentralAudit.supplement A B C :=
  form_mono (extra .facilities .customers .bits) ha hb hc

def top : Form :=
  let m := Form.facilities
  let n := Form.customers
  let U := polyPrepParamsInverse m
  let D := polyRunBudgetGridCap m U
  let T := polyComplexityRoundBound m U
  let b := polyRunBitBudgetRawBits m U (3*(1000*(m+1))+3*(1000*(m+1))+Form.bits)
  let M := m*D
  let w := runHeightsFieldBits U T b M
  let base := Form.lit BinaryScheduleEnvelope.top.weight*(Form.bits+1)^BinaryScheduleEnvelope.top.degree
  base+T*extra M n w

def totalBudget (m n L : ℕ) :=
  let U := PrepParams.inverse m
  let D := Complexity.grid m U
  let T := Complexity.rounds m U
  let b := RawRoundCost.width m L
  RealizedRounding.binaryBudget m n D U T b+RealizedRounding.visitBudget m n D T+
    T*CentralAudit.supplement (m*D) n (RunHeights.fieldBits U T b (m*D))

theorem budget (t : Table m n) (hm : 0 < m) :
    totalBudget m n (DenseSize.size t) ≤ top.weight*(DenseSize.size t+1)^top.degree := by
  let L := DenseSize.size t
  let mF := Form.facilities
  let uF := polyPrepParamsInverse mF
  let dF := polyRunBudgetGridCap mF uF
  let tF := polyComplexityRoundBound mF uF
  let bF := polyRunBitBudgetRawBits mF uF (3*(1000*(mF+1))+3*(1000*(mF+1))+Form.bits)
  let M := mF*dF
  let U := PrepParams.inverse m
  let D := Complexity.grid m U
  let T := Complexity.rounds m U
  let b := RawRoundCost.width m L
  let eU : Estimate m n L := ⟨U,uF,le_rfl⟩
  let eD : Estimate m n L := ⟨D,dF,Complexity.grid_polynomial m U⟩
  let eT : Estimate m n L := ⟨T,tF,Complexity.rounds_polynomial m U⟩
  let eb : Estimate m n L := ⟨b,bF,le_rfl⟩
  let eM : Estimate m n L := ⟨m*D,M,Nat.mul_le_mul_left m eD.sound⟩
  let fields := runHeightsFieldBits eU eT eb eM
  have hw := fields.sound
  dsimp only [fields] at hw
  rw [BinaryInterpret.runHeightsFieldBits_value,BinaryNatural.runHeightsFieldBits_nat,
    BinaryInterpret.runHeightsFieldBits_expression] at hw
  let w := RunHeights.fieldBits U T b (m*D)
  have hmore := extra_mono eM.sound (Nat.le_refl n) hw
  let baseline := BinaryScheduleEnvelope.top.weight*(L+1)^BinaryScheduleEnvelope.top.degree
  have base := BinaryScheduleEnvelope.for_table t (Or.inr hm)
  have total : totalBudget m n L ≤ baseline+T*CentralAudit.supplement (m*D) n w :=
    Nat.add_le_add_right base _
  have lifted : baseline+T*CentralAudit.supplement (m*D) n w ≤ top.eval m n L := by
    change _ ≤ baseline+tF.eval m n L*(extra M .customers (runHeightsFieldBits uF tF bF M)).eval m n L
    rw [extra_eval]
    exact Nat.add_le_add_left (Nat.mul_le_mul eT.sound hmore) _
  obtain ⟨hdm,hdn,_,_⟩ := DenseSize.covers t (Or.inr hm)
  exact total.trans (lifted.trans (bounded top m n L L hdm hdn le_rfl))

/-- The preparation and fee vector are supplied once by the outer program.
    No LP solve or repeated preparation occurs in this call. -/
theorem shared_table (t : Table m n) (hm : 0 < m) (w : Fin m → ℚ) (R : Fin n → ℚ)
    (A : Finset (RationalRun.Slot m (Complexity.grid m (PrepParams.inverse m))))
    (S : Fin n → Finset (RationalRun.Slot m (Complexity.grid m (PrepParams.inverse m))))
    (hd : ∀ j i, ScoreBits.Fits (t.problem.d j i) (RawRoundCost.width m (DenseSize.size t)))
    (hw : ∀ i, ScoreBits.Fits (w i) (RawRoundCost.width m (DenseSize.size t)))
    (hR : ∀ j, ScoreBits.Fits (R j) (RawRoundCost.width m (DenseSize.size t)))
    (hg : ScoreBits.Fits (1/(Complexity.grid m (PrepParams.inverse m):ℚ)) (RawRoundCost.width m (DenseSize.size t)))
    (hs : ScoreBits.Fits (1/(Complexity.stepDen m (PrepParams.inverse m):ℚ)) (RawRoundCost.width m (DenseSize.size t))) :
    let U := PrepParams.inverse m
    let T := Complexity.rounds m U
    let x := CentralRealized.executeRounds t.problem.d w R (1/(Complexity.grid m U:ℚ)) (1/(Complexity.stepDen m U:ℚ))
      U T (RawRoundCost.width m (DenseSize.size t)) A S hd hw hR hg hs
    x.binary+x.visits ≤ top.weight*(DenseSize.size t+1)^top.degree := by
  let U := PrepParams.inverse m
  let T := Complexity.rounds m U
  let x := CentralRealized.executeRounds t.problem.d w R (1/(Complexity.grid m U:ℚ)) (1/(Complexity.stepDen m U:ℚ))
      U T (RawRoundCost.width m (DenseSize.size t)) A S hd hw hR hg hs
  have problem : x.binary+x.visits ≤ totalBudget m n (DenseSize.size t) := by
    simpa only [totalBudget,Nat.add_assoc] using Nat.add_le_add x.binary_le x.visits_le
  exact problem.trans (budget t hm)

theorem for_table (t : Table m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) (k : ℕ) (hk : k ∈ ScaleGrid.candidates (m+1)) :
    let x := CentralRealized.atScale t v hv hm hn k hk
    let original := RealizedEnvelope.atScale t v hv hm hn k hk
    x.current.view=original.current.view ∧
    x.binary+x.visits ≤ top.weight*(DenseSize.size t+1)^top.degree := by
  let x := CentralRealized.atScale t v hv hm hn k hk
  have a : x.binary+x.visits ≤ totalBudget m n (DenseSize.size t) := by
    simpa only [totalBudget,Nat.add_assoc] using Nat.add_le_add x.binary_le x.visits_le
  exact ⟨CentralRealized.same t v hv hm hn k hk,a.trans (budget t hm)⟩

end UFL.CentralPolynomial
