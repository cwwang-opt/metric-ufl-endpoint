import UFL.PreparingBitPolynomial
import UFL.RegretBinarySolve

namespace UFL.FrontBitEnvelope
open UFL.PolynomialEnvelope UFL.UniformBudget UFL.PreparingBitPolynomial

def gateBudget (w k : Form) := k*gate (k*(w+1))
def scan (m w k a : Form) :=
  m*(InputEnvelope.rational (k*(w+1)+1)+1)+m*gateBudget w k+m*a

def naturalUpdate (m n t : Form) :=
  let w := t+3
  let overhead := 8*(w+1)^2
  let add := 3*w+overhead
  let sub := w+overhead
  n*(m*(add+sub+add))+m*add

def raw (m n b : Form) :=
  let T := polyRegretHorizon m n
  let w := b+n*(b+b+1+1)+polyRegretCharge m n+T+10
  let g := b+2*(T+1)
  let k := (1+m*4)+(1+n*(1+m*4+1))+1
  let start := n*scan m b 3 0+gateBudget b (1+4*n)
  let stage := n*scan m w 7 (gateBudget w 5+1)+
    m*((gateBudget w 3+1)+(gateBudget w (2*n+10)+1))+naturalUpdate m n T
  let cols := (T+3)+8*((T+3)+1)^2
  let extract := n*(m*gateBudget (T+1) 3)+m*(n*cols+gateBudget (T+1) 3)
  start+T*stage+extract+(m*(4*n+4)+6*(n*m)+3*n+4)+(gateBudget g (k+k+1)+1)+InputEnvelope.rational (n*(b+b+1+1)+1)

private theorem budget_mono {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    RegretBinaryExpr.budget a k ≤ RegretBinaryExpr.budget b k :=
  Nat.mul_le_mul_left _ (gate_mono (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1)))

theorem raw_bound (m n b : ℕ) : RegretBinarySolve.allowance m n b ≤ (raw .facilities .customers .bits).eval m n b := by
  let T := Regret.horizon m n
  let w := RegretBinaryRun.inputWidth m n b
  let k := RegretBinaryFinal.terms m n
  let g := b+Regret.outputBits m n
  let c := RegretBinaryMax.unitCost (RegretBinaryNat.width T)
  have ht : Regret.intBits T ≤ T+1 := Nat.add_le_add_right (Nat.log2_le_self _) 1
  have hg : g ≤ b+2*(T+1) := Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _
  have hext : RegretBinaryFinal.extractCost m n T ≤ 
      n*(m*RegretBinaryExpr.budget (T+1) 3)+m*(n*c+RegretBinaryExpr.budget (T+1) 3) :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (budget_mono ht 3)))
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (budget_mono ht 3) (n*c)))
  change RegretBinaryRun.startCost m n b+T*RegretBinaryRun.stageCost m n w T+RegretBinaryFinal.extractCost m n T+
    (m*(4*n+4)+6*(n*m)+3*n+4)+(RegretBinaryExpr.budget g (k+k+1)+1)+RationalWork.allowance (Regret.budgetBits n b+1) ≤ 
    RegretBinaryRun.startCost m n b+T*RegretBinaryRun.stageCost m n w T+
    (n*(m*RegretBinaryExpr.budget (T+1) 3)+m*(n*c+RegretBinaryExpr.budget (T+1) 3))+
    (m*(4*n+4)+6*(n*m)+3*n+4)+(RegretBinaryExpr.budget (b+2*(T+1)) (k+k+1)+1)+RationalWork.allowance (Regret.budgetBits n b+1)
  have h := budget_mono hg (k+k+1); omega

theorem uniform : ∃ C k : ℕ, ∀ m n b s : ℕ, m ≤ s → n ≤ s → b ≤ s →
    RegretBinarySolve.allowance m n b+BinaryPreparing.allowance m n (Regret.outputBits m n) b ≤ C*(s+1)^k := by
  obtain ⟨A,p,prep⟩ := dense_phase
  let R := raw .facilities .customers .bits
  refine ⟨R.weight+A,max R.degree p,?_⟩
  intro m n b s hm hn hb
  have h₁ := (raw_bound m n b).trans (bounded R m n b s hm hn hb)
  have h₂ := prep m n b s hm hn hb
  have lo : 0 < s+1 := by omega
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (h₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lo (Nat.le_max_left _ _))))
    (h₂.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lo (Nat.le_max_right _ _))))

end UFL.FrontBitEnvelope
