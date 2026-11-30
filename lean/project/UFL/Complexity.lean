import Std

/-!
# Integer scheduling and rational operand bounds for single-pivot rounding

`u` below is the inverse of the working tolerance, rounded up to an integer.
The schedule is an explicit choice satisfying the inequalities in Section 6.
The search below takes at most `d` iterations on input `d`. None of the
proofs use real-number oracles.
-/

namespace UFL.Complexity

/-- Exponent of an integer power of two that is at least the input. -/
def coverExp : Nat → Nat
  | 0 => 0
  | d + 1 =>
    let k := coverExp d
    if d + 1 ≤ 2 ^ k then k else k + 1

theorem coverExp_spec (d : Nat) :
    d ≤ 2 ^ coverExp d ∧ 2 ^ coverExp d ≤ 2 * (d + 1) ∧ coverExp d ≤ d := by
  induction d with
  | zero => decide
  | succ d ih =>
    simp only [coverExp]
    split
    · omega
    · rw [Nat.pow_succ]
      have hp := Nat.two_pow_pos (coverExp d)
      omega

theorem four_exp (k : Nat) : 4 * (k + 5) + 1 ≤ 2 ^ (k + 5) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 5 = (k + 5) + 1 by omega, Nat.pow_succ]
    omega

def scale (m u : Nat) := 100 * m * u
def exponent (m u : Nat) := coverExp (scale m u) + 5
def side (m u : Nat) := 2 ^ exponent m u
def grid (m u : Nat) := side m u * side m u
def horizon (m u : Nat) := 4 * exponent m u
def stepDen (m u : Nat) := 100 * u * (m + 2) * (horizon m u + 1)
def rounds (m u : Nat) := horizon m u * stepDen m u

/-- In particular the grid is exactly dyadic, despite using an integer formula. -/
theorem grid_is_dyadic (m u : Nat) : grid m u = 2 ^ (exponent m u + exponent m u) := by
  rw [Nat.pow_add]
  rfl

theorem side_bounds (m u : Nat) :
    scale m u ≤ side m u ∧ side m u ≤ 64 * (scale m u + 1) := by
  have h := coverExp_spec (scale m u)
  unfold side exponent
  rw [Nat.pow_add]
  change scale m u ≤ 2 ^ coverExp (scale m u) * 32 ∧
    2 ^ coverExp (scale m u) * 32 ≤ 64 * (scale m u + 1)
  omega

theorem horizon_bounds (m u : Nat) :
    horizon m u + 1 ≤ side m u ∧ horizon m u ≤ 4 * (scale m u + 5) := by
  constructor
  · exact four_exp (coverExp (scale m u))
  · have h := (coverExp_spec (scale m u)).2.2
    unfold horizon exponent
    omega

theorem hundred_inverse_le_side (m u : Nat) (hm : 1 ≤ m) :
    100 * u ≤ side m u := by
  have ha : 100 ≤ 100 * m := by omega
  exact Nat.le_trans (Nat.mul_le_mul_right u ha) (side_bounds m u).1

/-- The pruning and upward-grid error, in integer form. -/
theorem pruning_budget (m u : Nat) (hm : 1 ≤ m) :
    m * u * u ≤ grid m u := by
  have hmu : m * u ≤ scale m u := by
    unfold scale
    have h : m ≤ 100 * m := by omega
    exact Nat.mul_le_mul_right u h
  have hu := hundred_inverse_le_side m u hm
  have hu' : u ≤ side m u := by omega
  exact Nat.mul_le_mul (Nat.le_trans hmu (side_bounds m u).1) hu'

/-- Equivalent to `(horizon+1)/grid ≤ 1/(100*u)` for a positive inverse precision. -/
theorem grid_drift_budget (m u : Nat) (hm : 1 ≤ m) :
    100 * u * (horizon m u + 1) ≤ grid m u :=
  Nat.mul_le_mul (hundred_inverse_le_side m u hm) (horizon_bounds m u).1

theorem square_le_tail_den (m u : Nat) :
    grid m u * grid m u = 2 ^ horizon m u := by
  rw [grid_is_dyadic, ← Nat.pow_add]
  congr 1
  unfold horizon
  omega

/-- Equivalent to `5*grid/2^horizon ≤ 1/(20*u)` for positive `u`. -/
theorem completion_budget (m u : Nat) (hm : 1 ≤ m) :
    100 * u * grid m u ≤ 2 ^ horizon m u := by
  have hpos : 1 ≤ side m u := by
    have hh := (horizon_bounds m u).1
    omega
  have hsq : side m u ≤ grid m u := by
    have h := Nat.mul_le_mul_left (side m u) hpos
    simpa [grid] using h
  rw [← square_le_tail_den]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (hundred_inverse_le_side m u hm) hsq)

def sideBound (m u : Nat) := 64 * (scale m u + 1)
def horizonBound (m u : Nat) := 4 * (scale m u + 5)
def stepBound (m u : Nat) := 100 * u * (m + 2) * (horizonBound m u + 1)
def roundBound (m u : Nat) := horizonBound m u * stepBound m u

theorem grid_polynomial (m u : Nat) :
    grid m u ≤ sideBound m u * sideBound m u :=
  Nat.mul_le_mul (side_bounds m u).2 (side_bounds m u).2

theorem step_polynomial (m u : Nat) : stepDen m u ≤ stepBound m u :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (horizon_bounds m u).2 1)

theorem rounds_polynomial (m u : Nat) : rounds m u ≤ roundBound m u :=
  Nat.mul_le_mul (horizon_bounds m u).2 (step_polynomial m u)

/-- `rounds*stepDen⁻¹ = horizon` with no upward error in the number of rounds. -/
theorem exact_time (m u : Nat) : rounds m u = horizon m u * stepDen m u := rfl

/-- Cross-multiplied bounds for the step size in the time-discretization error. -/
theorem step_budget (m u : Nat) :
    50 * u * (2 * m + 2) * (horizon m u + 1) ≤ stepDen m u := by
  have h : 50 * (2 * m + 2) ≤ 100 * (m + 2) := by omega
  have h' := Nat.mul_le_mul_right u h
  have h'' := Nat.mul_le_mul_right (horizon m u + 1) h'
  simpa [stepDen, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h''

def taperDen (m u : Nat) := 1200 * u * (horizon m u + 1)
def coefficientDen (m u : Nat) := 100 * u * (rounds m u + 1)
def precisionBits (m u : Nat) := coverExp (taperDen m u + coefficientDen m u)

/-- A single dyadic working precision suffices for both taper and potential coefficients. -/
theorem precision_guarantee (m u : Nat) :
    taperDen m u ≤ 2 ^ precisionBits m u ∧
    coefficientDen m u ≤ 2 ^ precisionBits m u := by
  have h := (coverExp_spec (taperDen m u + coefficientDen m u)).1
  unfold precisionBits
  omega

theorem precision_polynomial (m u : Nat) :
    precisionBits m u ≤ 1200 * u * (horizonBound m u + 1) +
      100 * u * (roundBound m u + 1) := by
  have ht := Nat.mul_le_mul_left (1200 * u) (Nat.add_le_add_right (horizon_bounds m u).2 1)
  have hc := Nat.mul_le_mul_left (100 * u) (Nat.add_le_add_right (rounds_polynomial m u) 1)
  exact Nat.le_trans (coverExp_spec _).2.2 (Nat.add_le_add ht hc)

/-- Denominator of the n-th Taylor summand before the argument is inserted. -/
def taylorFactorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * taylorFactorial n

/-- On the reduced interval [0,1], the next alternating term after degree b
    is at most 2^(-b). The same integer bound applies to integral moments. -/
theorem taylor_degree_bits (b : Nat) : 2 ^ b ≤ taylorFactorial (b + 1) := by
  induction b with
  | zero => decide
  | succ b ih =>
    calc
      2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ (b + 2) * taylorFactorial (b + 1) := Nat.mul_le_mul (by omega) ih
      _ = taylorFactorial (b + 1 + 1) := rfl

/-- Upper width in units of 1/D for outward-rounded squaring on [0,1].
    Squaring expands widths by at most two, and endpoint rounding adds two units. -/
def projectedWidth (w : Nat) : Nat → Nat
  | 0 => w
  | t + 1 => 2 * projectedWidth w t + 2

theorem projectedWidth_closed (w t : Nat) :
    projectedWidth w t + 2 = 2 ^ t * (w + 2) := by
  induction t with
  | zero => simp [projectedWidth]
  | succ t ih =>
    calc
      projectedWidth w (t + 1) + 2 = 2 * (projectedWidth w t + 2) := by
        simp [projectedWidth, Nat.mul_add]
      _ = 2 * (2 ^ t * (w + 2)) := by rw [ih]
      _ = 2 ^ (t + 1) * (w + 2) := by
        simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]

/-- Two extra guard bits, in addition to the number of squarings, suffice for
    any initially certified interval spanning at most two units of the fine grid. -/
theorem guard_bits (b t w : Nat) (hw : w ≤ 2) :
    projectedWidth w t * 2 ^ b ≤ 2 ^ ((t + 2) + b) := by
  have he := projectedWidth_closed w t
  have hk := Nat.mul_le_mul_left (2 ^ t) (by omega : w + 2 ≤ 4)
  have hw' : projectedWidth w t ≤ 2 ^ t * 4 := by omega
  calc
    projectedWidth w t * 2 ^ b ≤ (2 ^ t * 4) * 2 ^ b := Nat.mul_le_mul_right _ hw'
    _ = 2 ^ ((t + 2) + b) := by rw [Nat.pow_add, Nat.pow_add]

/-- Upper bounds on the absolute numerator and denominator of a rational operand.
    The envelope does not require lowest terms and also bounds signed additions. -/
structure SizeEnvelope where
  num : Nat
  den : Nat

def Fits (v : SizeEnvelope) (bits : Nat) : Prop :=
  v.num ≤ 2 ^ bits ∧ v.den ≤ 2 ^ bits

def SizeEnvelope.product (v w : SizeEnvelope) : SizeEnvelope :=
  ⟨v.num * w.num, v.den * w.den⟩

def SizeEnvelope.sum (v w : SizeEnvelope) : SizeEnvelope :=
  ⟨v.num * w.den + w.num * v.den, v.den * w.den⟩

theorem product_fits {v w : SizeEnvelope} {b c : Nat} (hv : Fits v b) (hw : Fits w c) :
    Fits (v.product w) (b + c) := by
  unfold Fits SizeEnvelope.product
  rw [Nat.pow_add]
  exact ⟨Nat.mul_le_mul hv.1 hw.1, Nat.mul_le_mul hv.2 hw.2⟩

theorem sum_fits {v w : SizeEnvelope} {b c : Nat} (hv : Fits v b) (hw : Fits w c) :
    Fits (v.sum w) (b + c + 1) := by
  have h₁ := Nat.mul_le_mul hv.1 hw.2
  have h₂ := Nat.mul_le_mul hw.1 hv.2
  have h₃ := Nat.mul_le_mul hv.2 hw.2
  rw [Nat.mul_comm (2 ^ c) (2 ^ b)] at h₂
  unfold Fits SizeEnvelope.sum
  rw [Nat.pow_succ, Nat.pow_add]
  change v.num * w.den + w.num * v.den ≤ (2 ^ b * 2 ^ c) * 2 ∧
    v.den * w.den ≤ (2 ^ b * 2 ^ c) * 2
  exact ⟨by omega, by omega⟩

def sumEnvelope : List SizeEnvelope → SizeEnvelope
  | [] => ⟨0, 1⟩
  | v :: vs => v.sum (sumEnvelope vs)

/-- For a sum of N rationals, the unreduced numerator and denominator each fit
    the stated exponent bound. Signed sums are bounded by the same envelope. -/
theorem sumEnvelope_fits (xs : List SizeEnvelope) (b : Nat) (h : ∀ x ∈ xs, Fits x b) :
    Fits (sumEnvelope xs) (xs.length * (b + 1)) := by
  induction xs with
  | nil => simp [sumEnvelope, Fits]
  | cons a xs ih =>
    have ha := h a (by simp)
    have hx := ih (fun x hx ↦ h x (by simp [hx]))
    have hh := sum_fits ha hx
    simpa [sumEnvelope, Nat.succ_mul, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hh

/-- Operand growth of the actual two-moment expression: first-moment product
    plus the sum of the independent diagonal corrections. -/
theorem second_moment_fits (mass cost diagonal : List SizeEnvelope) (b : Nat)
    (hm : ∀ v ∈ mass, Fits v b) (hc : ∀ v ∈ cost, Fits v b)
    (hd : ∀ v ∈ diagonal, Fits v b) :
    Fits (((sumEnvelope mass).product (sumEnvelope cost)).sum (sumEnvelope diagonal))
      ((mass.length + cost.length + diagonal.length) * (b + 1) + 1) := by
  have h := sum_fits (product_fits (sumEnvelope_fits mass b hm) (sumEnvelope_fits cost b hc))
    (sumEnvelope_fits diagonal b hd)
  simpa [Nat.add_mul, Nat.add_assoc] using h

/-- Exact representation of an integer discount raised to the t-th power. -/
def discountPair (d t : Nat) : SizeEnvelope := ⟨(d - 1) ^ t, d ^ t⟩

theorem discount_fits (d t : Nat) : Fits (discountPair d t) (t * coverExp d) := by
  induction t with
  | zero => simp [Fits, discountPair]
  | succ t ih =>
    have hd := (coverExp_spec d).1
    have hd' : d - 1 ≤ 2 ^ coverExp d := by omega
    have h₁ := Nat.mul_le_mul ih.1 hd'
    have h₂ := Nat.mul_le_mul ih.2 hd
    simpa [Fits, discountPair, Nat.succ_mul, Nat.pow_add, Nat.pow_succ] using And.intro h₁ h₂

/-- The binary encodings of both integers in the exact terminal discount have
    length at most one more than the polynomial on the right-hand side. -/
theorem terminal_discount_bits (m u : Nat) :
    rounds m u * coverExp (stepDen m u) ≤ roundBound m u * stepBound m u :=
  Nat.mul_le_mul (rounds_polynomial m u)
    (Nat.le_trans (coverExp_spec _).2.2 (step_polynomial m u))

/-- Positive weights are the two numerators of the conditional probabilities.
    Scores can be cleared to a common denominator before using this exact bound. -/
theorem supported_binary_choice (p q a b : Nat) (h : 0 < p + q) :
    (0 < p ∧ (p + q) * a ≤ p * a + q * b) ∨
    (0 < q ∧ (p + q) * b ≤ p * a + q * b) := by
  by_cases hp : p = 0
  · subst p
    right
    simpa using h
  by_cases hq : q = 0
  · subst q
    left
    simpa using h
  by_cases hab : a ≤ b
  · left
    exact ⟨by omega, by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left q hab) _⟩
  · right
    exact ⟨by omega, by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left p (by omega : b ≤ a)) _⟩

/-- A finite sum of one-step integer upper bounds gives a linear accumulated
    error; useful after clearing denominators of rational upper enclosures. -/
theorem accumulated_error (cost : Nat → Nat) (allowance : Nat)
    (h : ∀ t, cost (t + 1) ≤ cost t + allowance) (t : Nat) :
    cost t ≤ cost 0 + t * allowance := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hn := h t
    rw [Nat.succ_mul]
    omega

end UFL.Complexity
