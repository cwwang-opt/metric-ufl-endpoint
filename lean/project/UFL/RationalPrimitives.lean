import UFL.RationalWork
import UFL.RatHeight

namespace UFL.RationalPrimitives
open UFL.RationalWork

theorem neg_fits {w : ℕ} {q : ℚ} (hq : Fits q w) : Fits (-q) w := by
  simpa [Fits,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den] using hq

def sub (w : ℕ) (x y : ℚ) := RationalWork.add w x (-y)

theorem subtraction (w : ℕ) (x y : ℚ) (hx : Fits x w) (hy : Fits y w) :
    (sub w x y).correct (x-y) ∧ (sub w x y).cells ≤ allowance w := by
  simpa only [sub,sub_eq_add_neg] using addition w x (-y) hx (neg_fits hy)

def compare (w : ℕ) (x y : ℚ) : Bool × ℕ :=
  let a := cross w x y
  let b := cross w y x
  let z := SignedBinary.add (2*w+1) a.value (-b.value)
  (decide (z.value ≤ 0),a.cells+b.cells+z.cells+2*w+2)

theorem comparison (w : ℕ) (x y : ℚ) (hx : Fits x w) (hy : Fits y w) :
    (compare w x y).1=decide (x ≤ y) ∧ (compare w x y).2 ≤ allowance w := by
  let a := cross w x y
  let b := cross w y x
  let z := SignedBinary.add (2*w+1) a.value (-b.value)
  obtain ⟨ha,ac,asize⟩ := cross_spec hx hy
  obtain ⟨hb,bc,bsize⟩ := cross_spec hy hx
  have hs : a.value.natAbs+(-b.value).natAbs < 2^(2*w+1) := by
    simp only [Int.natAbs_neg,a,b,pow_succ]; omega
  obtain ⟨hz,zc⟩ := SignedBinary.signed_add (2*w+1) a.value (-b.value) hs
  change z.value=a.value + -b.value at hz
  have he : z.value=x.num*y.den-y.num*x.den := by rw [hz]; change _+ -_=_; rw [←ha,←hb]; rfl
  refine ⟨?_,?_⟩
  · change decide (z.value ≤ 0)=decide (x ≤ y)
    simp only [he,sub_nonpos,Rat.le_iff]
  · change a.cells ≤ _ at ac
    change b.cells ≤ _ at bc
    change z.cells ≤ _ at zc
    change a.cells+b.cells+z.cells+2*w+2 ≤ allowance w
    dsimp [allowance]; nlinarith [Nat.zero_le w]

def div (w : ℕ) (x y : ℚ) := mul (w+1) x y⁻¹

theorem division (w : ℕ) (x y : ℚ) (hx : Fits x w) (hy : Fits y w) :
    (div w x y).correct (x/y) ∧ (div w x y).cells ≤ allowance (w+1) := by
  have hp := Nat.two_pow_pos w
  have inc : 2^w < 2^(w+1) := by rw [pow_succ]; omega
  have h : UFL.ScoreBits.Fits y w := ⟨hy.1.le,hy.2.le⟩
  have hi := UFL.RatHeight.inv_fits h
  simpa only [div,div_eq_mul_inv] using
    multiply (w+1) x y⁻¹ ⟨hx.1.trans inc,hx.2.trans inc⟩ ⟨hi.1.trans_lt inc,hi.2.trans_lt inc⟩

end UFL.RationalPrimitives
