import UFL.ScalarProgram
import UFL.ClockBits

/-! The full clock and its three moment coefficients as executable bit-evaluated
    formulas. Both factorials and powers are generated from small literals. -/
namespace UFL.CompiledClock
open UFL.ScalarProgram UFL.ScoreBits UFL.RatHeight UFL.Precision UFL.ClockCoefficients

def power (x : Expr) : ℕ → Expr
  | 0 => .input 1
  | k+1 => .node .mul (power x k) x

def fact : ℕ → Expr
  | 0 => .input 1
  | k+1 => .node .mul (.input ((k+1:ℕ):ℚ)) (fact k)

def term (x : ℚ) (j : Option ℕ) (k : ℕ) : Expr :=
  .node .div (power (.input x) k) (match j with
    | none => fact k
    | some i => .node .mul (fact k) (.input ((k+i:ℕ):ℚ)))

def series (x : ℚ) (j : Option ℕ) : ℕ → Expr
  | 0 => .input 0
  | k+1 => .node .add (series x j k) (term x j k)

@[simp] theorem power_value (x : Expr) (k : ℕ) : value (power x k)=(value x)^k := by
  induction k with | zero => simp [power,value] | succ k ih => simp [power,value,gate,ih,pow_succ]

@[simp] theorem fact_value (k : ℕ) : value (fact k)=(k.factorial:ℚ) := by
  induction k with | zero => simp [fact,value] | succ k ih => simp [fact,value,gate,ih,Nat.factorial_succ]

@[simp] theorem exp_value (x : ℚ) (k : ℕ) : value (series x none k)=expRat k x := by
  induction k with
  | zero => simp [series,value,expRat]
  | succ k ih => simp [series,value,gate,term,ih,expRat,Finset.sum_range_succ]

@[simp] theorem moment_value (x : ℚ) (j k : ℕ) : value (series x (some j) k)=
    ∑ i ∈ Finset.range k, x^i/((i.factorial:ℚ)*((i:ℚ)+j)) := by
  induction k with
  | zero => simp [series,value]
  | succ k ih => simp [series,value,gate,term,ih,Finset.sum_range_succ]

@[simp] theorem power_size (x : Expr) (k : ℕ) : size (power x k)=1+k*(size x+1) := by
  induction k with
  | zero => simp [power,size]
  | succ k ih => simp only [power,size,ih,Nat.add_mul,Nat.one_mul]; omega

@[simp] theorem factor_size (k : ℕ) : size (fact k)=2*k+1 := by
  induction k with | zero => rfl | succ k ih => simp only [fact,size,ih]; omega

@[simp] theorem exp_size (x : ℚ) (k : ℕ) : size (series x none k)=2*k*k+2*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [series,term,size,ih,power_size,factor_size]; ring

@[simp] theorem moment_size (x : ℚ) (j k : ℕ) : size (series x (some j) k)=2*k*k+4*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [series,term,size,ih,power_size,factor_size]; ring

private theorem nat_leaf (k b : ℕ) (h : k ≤ b) : Fits (k:ℚ) b :=
  nat_fits _ _ (h.trans (Nat.le_of_lt Nat.lt_two_pow_self))

theorem power_leaves (b : ℕ) (x : Expr) (hx : Leaves b x) (k : ℕ) : Leaves b (power x k) := by
  induction k with | zero => exact one_b _ | succ k ih => exact ⟨ih,hx⟩

theorem factor_leaves (b k : ℕ) (hk : k ≤ b) : Leaves b (fact k) := by
  induction k with | zero => exact one_b _ | succ k ih => exact ⟨nat_leaf _ _ hk,ih (by omega)⟩

theorem series_leaves (x : ℚ) (j : Option ℕ) (b k : ℕ) (hx : Fits x b)
    (hk : k+2 ≤ b) (hj : ∀ i ∈ j, i ≤ 2) : Leaves b (series x j k) := by
  induction k with
  | zero => exact zero_b _
  | succ k ih =>
    refine ⟨ih (by omega),power_leaves _ (.input x) hx _,?_⟩
    cases j with
    | none => exact factor_leaves _ _ (by omega)
    | some i => exact ⟨factor_leaves _ _ (by omega),nat_leaf _ _ (by have := hj i (by simp); omega)⟩

inductive Kind where | clock | slope | intercept | taper | discount

def program (kind : Kind) (n r : ℕ) (x : ℚ) : Expr :=
  let moments := series (-x) (some 2) n
  let slope := Expr.node .mul (.input 2) moments
  match kind with
  | .clock => power (.node .low (.input 1) (.node .high (.input 0) (series (-x) none n))) r
  | .slope => slope
  | .intercept => .node .sub (.node .sub (.input 3)
      (.node .mul (.input 2) (series (-x) (some 1) n))) (.node .mul (.input x) slope)
  | .taper => .node .low (.input (1/2)) (.node .high (.input (1/8)) moments)
  | .discount => power (.node .sub (.input 1) (.input x)) r

def specification (kind : Kind) (n r : ℕ) (x : ℚ) : ℚ := match kind with
  | .clock => clockRat n r x | .slope => slope n x | .intercept => intercept n x
  | .taper => taper n x | .discount => (1-x)^r

theorem program_value (kind : Kind) (n r : ℕ) (x : ℚ) :
    value (program kind n r x)=specification kind n r x := by
  cases kind <;> simp [program,specification,value,gate,clockRat,ClockCoefficients.slope,intercept,taper,pMoment,aRat]

def lengthBound (n r : ℕ) := 100*(r+1)*(n+1)^2

theorem program_size (kind : Kind) (n r : ℕ) (x : ℚ) : size (program kind n r x) ≤ lengthBound n r := by
  cases kind <;> simp only [program,size,power_size,exp_size,moment_size,lengthBound] <;> ring_nf <;> omega

theorem program_leaves (kind : Kind) (n r b : ℕ) (x : ℚ) (hx : Fits x b) (hb : n+3 ≤ b) :
    Leaves b (program kind n r x) := by
  have h0 : Fits (0:ℚ) b := zero_b _
  have h1 : Fits (1:ℚ) b := one_b _
  have h2 : Fits (2:ℚ) b := nat_leaf 2 b (by omega)
  have h3 : Fits (3:ℚ) b := nat_leaf 3 b (by omega)
  have hhalf : Fits (1/2:ℚ) b := fits_mono (by unfold Fits; decide +kernel : Fits (1/2:ℚ) 3) (by omega)
  have heighth : Fits (1/8:ℚ) b := fits_mono (by unfold Fits; decide +kernel : Fits (1/8:ℚ) 3) (by omega)
  have he := series_leaves (-x) none b n (neg_fits hx) (by omega) (by simp)
  have hm1 := series_leaves (-x) (some 1) b n (neg_fits hx) (by omega) (by simp)
  have hm2 := series_leaves (-x) (some 2) b n (neg_fits hx) (by omega) (by simp)
  cases kind with
  | clock => apply power_leaves; exact ⟨h1,h0,he⟩
  | slope => exact ⟨h2,hm2⟩
  | intercept => exact ⟨⟨h3,h2,hm1⟩,hx,h2,hm2⟩
  | taper => exact ⟨hhalf,heighth,hm2⟩
  | discount => apply power_leaves; exact ⟨h1,hx⟩

theorem execution (kind : Kind) (n r b : ℕ) (x : ℚ) (hx : Fits x b) (hb : n+3 ≤ b) :
    let H := lengthBound n r*(b+1)
    let e := program kind n r x
    let out := execute b H e (program_leaves kind n r b x hx hb)
      (Nat.mul_le_mul_right _ (program_size kind n r x))
    out.value=specification kind n r x ∧ out.cells ≤ lengthBound n r*perGate H := by
  refine ⟨(execute _ _ _ _ _).correct.trans (program_value _ _ _ _),?_⟩
  exact (execute_cost _ _ _ _ _).trans (Nat.mul_le_mul_right _ (program_size _ _ _ _))

end UFL.CompiledClock
