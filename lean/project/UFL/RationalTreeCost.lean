import UFL.PhysicalOperands
import UFL.RationalPrimitives

/-! Canonical rational fields coming from the binary simulator feed the next
    node directly. The mathematical specification is used only in erased proofs. -/
namespace UFL.RationalWork.Fields

def pack (s : RationalWork.Fields) {q : ℚ} (h : s.correct q) : ℚ where
  num := s.num
  den := s.den
  den_nz := by rw [h.2]; exact q.den_nz
  reduced := by rw [h.1,h.2]; exact q.reduced

theorem pack_eq (s : RationalWork.Fields) {q : ℚ} (h : s.correct q) : s.pack h=q :=
  Rat.ext h.1 h.2

end UFL.RationalWork.Fields

namespace UFL.RationalTreeCost
open UFL.ScoreOperands

structure Out (q : ℚ) where
  value : ℚ
  cells : ℕ
  correct : value=q

theorem strict_fits {q : ℚ} {h : ℕ} (hh : ScoreBits.Fits q h) : RationalWork.Fits q (h+1) := by
  have hp := Nat.two_pow_pos h
  have hi : 2^h < 2^(h+1) := by rw [pow_succ]; omega
  exact ⟨hh.1.trans_lt hi,hh.2.trans_lt hi⟩

def operation : Op → ℚ → ℚ → ℚ
  | .add => (·+·)
  | .sub => (·-·)
  | .mul => (·*·)

def fields (w : ℕ) : Op → ℚ → ℚ → RationalWork.Fields
  | .add => RationalWork.add w
  | .sub => RationalPrimitives.sub w
  | .mul => RationalWork.mul w

theorem primitive (op : Op) (w : ℕ) (x y : ℚ) (hx : RationalWork.Fits x w) (hy : RationalWork.Fits y w) :
    (fields w op x y).correct (operation op x y) ∧ (fields w op x y).cells ≤ RationalWork.allowance w := by
  cases op with
  | add => exact RationalWork.addition w x y hx hy
  | sub => exact RationalPrimitives.subtraction w x y hx hy
  | mul => exact RationalWork.multiply w x y hx hy

def join (op : Op) (h : ℕ) {a b : ℚ} (x : Out a) (y : Out b)
    (ha : ScoreBits.Fits a h) (hb : ScoreBits.Fits b h) : Out (operation op a b) :=
  let z := fields (h+1) op x.value y.value
  have hx : RationalWork.Fits x.value (h+1) := by rw [x.correct]; exact strict_fits ha
  have hy : RationalWork.Fits y.value (h+1) := by rw [y.correct]; exact strict_fits hb
  have hz := (primitive op (h+1) x.value y.value hx hy).1
  ⟨z.pack hz,x.cells+y.cells+z.cells,by rw [RationalWork.Fields.pack_eq _ hz,x.correct,y.correct]⟩

theorem join_cost (op : Op) (h : ℕ) {a b : ℚ} (x : Out a) (y : Out b)
    (ha : ScoreBits.Fits a h) (hb : ScoreBits.Fits b h) :
    (join op h x y ha hb).cells ≤ x.cells+y.cells+RationalWork.allowance (h+1) :=
  Nat.add_le_add_left (primitive op (h+1) x.value y.value
    (by rw [x.correct]; exact strict_fits ha) (by rw [y.correct]; exact strict_fits hb)).2 _

theorem node_value (op : Op) (x y : Tree) :
    operation op (eval x).value (eval y).value=(eval (.node op x y)).value := by cases op <;> rfl

def execute (h : ℕ) : (e : Tree) → All h e → Out (eval e).value
  | .lit q, _ => ⟨q,0,rfl⟩
  | .node op x y, hh =>
    let a := execute h x hh.2.1
    let b := execute h y hh.2.2
    let z := join op h a b (all_value x hh.2.1) (all_value y hh.2.2)
    ⟨z.value,z.cells,z.correct.trans (node_value op x y)⟩

theorem execute_cost (h : ℕ) (e : Tree) (hh : All h e) :
    (execute h e hh).cells ≤ (eval e).ops*RationalWork.allowance (h+1) := by
  induction e with
  | lit q => simp [execute,eval,StepCounts.atom]
  | node op x y hx hy =>
    have hc := join_cost op h (execute h x hh.2.1) (execute h y hh.2.2)
      (all_value x hh.2.1) (all_value y hh.2.2)
    have ops : (eval (.node op x y)).ops=(eval x).ops+(eval y).ops+1 := by cases op <;> rfl
    rw [ops,Nat.add_mul,Nat.one_mul,Nat.add_mul]
    exact hc.trans (Nat.add_le_add_right (Nat.add_le_add (hx hh.2.1) (hy hh.2.2)) _)

def visits : Tree → ℕ
  | .lit _ => 1
  | .node _ x y => visits x+visits y+1

theorem visit_count (e : Tree) : visits e=2*(eval e).ops+1 := by
  induction e with
  | lit q => rfl
  | node op x y hx hy =>
    have h : (eval (.node op x y)).ops=(eval x).ops+(eval y).ops+1 := by cases op <;> rfl
    rw [visits,hx,hy,h]; omega

/-- Word-copy model: up to four rational records (sign, numerator magnitude,
    denominator) transferred per visited node in addition to the binary ALU. -/
theorem tree_charge (h : ℕ) (e : Tree) (hh : All h e) :
    (execute h e hh).cells+visits e*(8*(h+2)) ≤
      (eval e).ops*RationalWork.allowance (h+1)+(2*(eval e).ops+1)*(8*(h+2)) := by
  rw [visit_count]
  exact Nat.add_le_add_right (execute_cost h e hh) _

theorem objective (p : Controller.Data N J) (u M : ℕ) (hp : RunHeights.Bounded p u) (hN : N≤M)
    (z : Option (Fin N)) (v : DeRand.Vector N) (hv : ∀ i, ScoreBits.Fits (v i) (2*u+1)) :
    let H := PhysicalOperands.objectiveWidth M J u
    let e := PhysicalOperands.objectiveTree p z v
    let hh := PhysicalOperands.objective_peak p u M hp hN z v hv
    let result := execute H e hh
    result.value=(p.source z).value v ∧
      result.cells ≤ StepCounts.scoreCost N J N*RationalWork.allowance (H+1) := by
  let e := PhysicalOperands.objectiveTree p z v
  let H := PhysicalOperands.objectiveWidth M J u
  let hh := PhysicalOperands.objective_peak p u M hp hN z v hv
  have he : eval e=StepCounts.stage (p.baseFee z) p.fees (p.rows z) v := stage_tree_eval _ _ _ _
  have hsrc := RunCounts.score_measure p z v
  refine ⟨(execute H e hh).correct.trans ((congrArg StepCounts.Measured.value he).trans hsrc.1),?_⟩
  exact (execute_cost H e hh).trans (Nat.mul_le_mul_right _ (((congrArg StepCounts.Measured.ops he).le).trans hsrc.2))

end UFL.RationalTreeCost
