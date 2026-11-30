import UFL.RationalTreeCost

/-! Bit-evaluated arithmetic and comparison formulas, including division by zero
    with Lean's total rational convention. Bounds depend on formula length and
    the input bit width, irrespective of the operation or the comparison branch. -/
namespace UFL.ScalarProgram
open UFL.ScoreBits UFL.RatHeight UFL.RationalTreeCost

inductive Gate where | add | sub | mul | div | low | high | flag
  deriving DecidableEq

def gate : Gate → ℚ → ℚ → ℚ
  | .add => (·+·)
  | .sub => (·-·)
  | .mul => (·*·)
  | .div => (·/·)
  | .low => min
  | .high => max
  | .flag => fun x y ↦ if x ≤ y then 1 else 0

inductive Expr where
  | input (q : ℚ)
  | node (op : Gate) (x y : Expr)

def value : Expr → ℚ
  | .input q => q
  | .node op x y => gate op (value x) (value y)

def size : Expr → ℕ
  | .input _ => 1
  | .node _ x y => size x+size y+1

def Leaves (b : ℕ) : Expr → Prop
  | .input q => Fits q b
  | .node _ x y => Leaves b x ∧ Leaves b y

theorem gate_fits (op : Gate) {x y : ℚ} {b c : ℕ} (hx : Fits x b) (hy : Fits y c) :
    Fits (gate op x y) (b+c+1) := by
  cases op with
  | add => exact add_fits hx hy
  | sub => exact sub_fits hx hy
  | mul => exact fits_mono (mul_fits hx hy) (by omega)
  | div => exact fits_mono (div_fits hx hy) (by omega)
  | low => change Fits (min x y) _; rcases le_total x y with h|h
           · rw [min_eq_left h]; exact fits_mono hx (by omega)
           · rw [min_eq_right h]; exact fits_mono hy (by omega)
  | high => change Fits (max x y) _; rcases le_total x y with h|h
            · rw [max_eq_right h]; exact fits_mono hy (by omega)
            · rw [max_eq_left h]; exact fits_mono hx (by omega)
  | flag => by_cases h : x ≤ y <;> simp [gate,h] <;> first | apply one_b | apply zero_b

theorem bounded (e : Expr) (b : ℕ) (h : Leaves b e) : Fits (value e) (size e*(b+1)) := by
  induction e with
  | input q => exact fits_mono h (by simp [size])
  | node op x y hx hy =>
    apply fits_mono (gate_fits op (hx h.1) (hy h.2)); simp only [size,Nat.add_mul,Nat.one_mul]; omega

private def compareResult (op : Gate) (z : Bool) (x y : ℚ) : ℚ :=
  match op with
  | .low => if z then x else y
  | .high => if z then y else x
  | _ => if z then 1 else 0

private theorem compare_right (op : Gate) (hs : op = .low ∨ op = .high ∨ op = .flag) (x y : ℚ) :
    compareResult op (decide (x ≤ y)) x y = gate op x y := by
  rcases hs with rfl|rfl|rfl <;> by_cases h : x ≤ y <;>
    simp [compareResult,gate,h,le_of_not_ge]

private def compareGate (op : Gate) (hs : op = .low ∨ op = .high ∨ op = .flag) (H : ℕ)
    (x y : ℚ) (hx : Fits x H) (hy : Fits y H) : Out (gate op x y) :=
  let q := RationalPrimitives.compare (H+1) x y
  ⟨compareResult op q.1 x y,q.2,by
    rw [(RationalPrimitives.comparison _ _ _ (strict_fits hx) (strict_fits hy)).1]
    exact compare_right op hs x y⟩

private def binary (H : ℕ) (op : Gate) (x y : ℚ) (hx : Fits x H) (hy : Fits y H) : Out (gate op x y) :=
  match op with
  | .add => join .add H ⟨x,0,rfl⟩ ⟨y,0,rfl⟩ hx hy
  | .sub => join .sub H ⟨x,0,rfl⟩ ⟨y,0,rfl⟩ hx hy
  | .mul => join .mul H ⟨x,0,rfl⟩ ⟨y,0,rfl⟩ hx hy
  | .div =>
    let q := RationalPrimitives.div (H+1) x y
    let hq := (RationalPrimitives.division _ _ _ (strict_fits hx) (strict_fits hy)).1
    ⟨q.pack hq,q.cells,RationalWork.Fields.pack_eq _ hq⟩
  | .low => compareGate .low (Or.inl rfl) H x y hx hy
  | .high => compareGate .high (Or.inr (Or.inl rfl)) H x y hx hy
  | .flag => compareGate .flag (Or.inr (Or.inr rfl)) H x y hx hy

/-- Includes the larger word used by division and a word transfer allowance. -/
def perGate (H : ℕ) := RationalWork.allowance (H+1)+RationalWork.allowance (H+2)+16*(H+3)

private theorem binary_cost (H : ℕ) (op : Gate) (x y : ℚ) (hx : Fits x H) (hy : Fits y H) :
    (binary H op x y hx hy).cells ≤ perGate H := by
  have ha : RationalWork.allowance (H+1) ≤ perGate H := by unfold perGate; omega
  have hb : RationalWork.allowance (H+2) ≤ perGate H := by unfold perGate; omega
  have hc := (RationalPrimitives.comparison _ _ _ (strict_fits hx) (strict_fits hy)).2.trans ha
  cases op with
  | add => exact (join_cost .add H ⟨x,0,rfl⟩ ⟨y,0,rfl⟩ hx hy).trans (by simpa using ha)
  | sub => exact (join_cost .sub H ⟨x,0,rfl⟩ ⟨y,0,rfl⟩ hx hy).trans (by simpa using ha)
  | mul => exact (join_cost .mul H ⟨x,0,rfl⟩ ⟨y,0,rfl⟩ hx hy).trans (by simpa using ha)
  | div => exact (RationalPrimitives.division _ _ _ (strict_fits hx) (strict_fits hy)).2.trans hb
  | low => exact hc
  | high => exact hc
  | flag => exact hc

private theorem children {e f : Expr} {op : Gate} {b H : ℕ} (h : size (.node op e f)*(b+1) ≤ H) :
    size e*(b+1) ≤ H ∧ size f*(b+1) ≤ H := by
  simp only [size,Nat.add_mul,Nat.one_mul] at h; omega

def execute (b H : ℕ) : (e : Expr) → Leaves b e → size e*(b+1) ≤ H → Out (value e)
  | .input q, _, _ => ⟨q,0,rfl⟩
  | .node op x y, hh, hs =>
    let a := execute b H x hh.1 (children hs).1
    let c := execute b H y hh.2 (children hs).2
    let z := binary H op a.value c.value (a.correct.symm ▸ fits_mono (bounded x b hh.1) (children hs).1)
      (c.correct.symm ▸ fits_mono (bounded y b hh.2) (children hs).2)
    ⟨z.value,a.cells+c.cells+z.cells,by rw [z.correct,a.correct,c.correct]; rfl⟩

theorem execute_cost (b H : ℕ) (e : Expr) (hh : Leaves b e) (hs : size e*(b+1) ≤ H) :
    (execute b H e hh hs).cells ≤ size e*perGate H := by
  induction e with
  | input q => exact Nat.zero_le _
  | node op x y ix iy =>
    unfold execute
    simpa only [size,Nat.add_mul,Nat.one_mul] using
      (Nat.add_le_add (Nat.add_le_add (ix hh.1 (children hs).1) (iy hh.2 (children hs).2))
        (binary_cost H op _ _ _ _))

theorem simulation (b : ℕ) (e : Expr) (hh : Leaves b e) :
    let H := size e*(b+1)
    let out := execute b H e hh (Nat.le_refl _)
    out.value=value e ∧ out.cells ≤ size e*perGate H :=
  ⟨(execute b _ e hh (Nat.le_refl _)).correct,execute_cost _ _ _ _ _⟩

end UFL.ScalarProgram
