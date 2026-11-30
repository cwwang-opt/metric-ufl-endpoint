import UFL.FrontListPrepare
import UFL.FrontBitEnvelope

namespace UFL.FrontListPolynomial
open UFL.PolynomialEnvelope UFL.UniformBudget

def extra (m n D : ℕ) := 4*m*D+2*m+D+n*D*(6*(m*D)+5)

theorem exact_extra (m n b c : ℕ) :
    FrontListPrepare.allowance m n b c=BinaryPreparing.allowance m n b c+extra m n (ExecPipeline.gridSize m) := by
  unfold FrontListPrepare.allowance BinaryPreparing.allowance FrontListGrid.charge FrontListPrefix.stepCost
    FrontListPrefix.cmpCost extra
  ring

def form (m n : Form) :=
  let D := polyRunBudgetGridCap m (polyPrepParamsInverse m)
  4*m*D+2*m+D+n*D*(6*(m*D)+5)

theorem uniform : ∃ A k : ℕ, ∀ m n b s : ℕ, m ≤ s → n ≤ s → b ≤ s →
    RegretBinarySolve.allowance m n b+FrontListPrepare.allowance m n (Regret.outputBits m n) b ≤ A*(s+1)^k := by
  obtain ⟨C,p,old⟩ := FrontBitEnvelope.uniform
  let F := form .facilities .customers
  refine ⟨C+F.weight,max p F.degree,?_⟩
  intro m n b s hm hn hb
  let D := ExecPipeline.gridSize m
  let G := RunBudget.gridCap m (PrepParams.inverse m)
  have fit : D ≤ G := Complexity.grid_polynomial m (PrepParams.inverse m)
  have h : extra m n D ≤ F.eval m n b := by
    change 4*m*D+2*m+D+n*D*(6*(m*D)+5) ≤ 4*m*G+2*m+G+n*G*(6*(m*G)+5)
    gcongr
  have a := old m n b s hm hn hb
  have e := h.trans (bounded F m n b s hm hn hb)
  have pos : 0 < s+1 := by omega
  rw [exact_extra,←Nat.add_assoc,Nat.add_mul]
  exact Nat.add_le_add
    (a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_max_left _ _))))
    (e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_max_right _ _))))

end UFL.FrontListPolynomial
