import UFL.BinaryProduct
import UFL.BinaryNormalize

namespace UFL.SignedBinary
open UFL.BinaryWords UFL.BinaryProduct UFL.BinaryWork

structure Number where
  value : ℤ
  cells : ℕ

def naturalSum (w a b : ℕ) : Number :=
  let t := plus w (encode w a) (encode w b)
  ⟨(val t.out:ℤ),t.cells+4*(w+1)⟩

theorem natural_sum (w a b : ℕ) (h : a+b < 2^w) :
    (naturalSum w a b).value=(a:ℤ)+b ∧ (naturalSum w a b).cells ≤ 8*(w+1) := by
  have ha : a < 2^w := by omega
  have hb : b < 2^w := by omega
  have t := addition w (encode w a) (encode w b) (encode_length _ _).le (encode_length _ _).le
    (by rw [encode_val _ _ ha,encode_val _ _ hb]; exact h)
  rw [encode_val _ _ ha,encode_val _ _ hb] at t
  simp only [naturalSum,t.1,t.2.2,Nat.cast_add,true_and]; omega

def differenceInt (w a b : ℕ) : Number :=
  let x := encode w a
  let y := encode w b
  let t := sub w x y false
  if t.carry then
    let u := sub w y x false
    ⟨-(val u.out:ℤ),t.cells+u.cells+4*(w+1)⟩
  else ⟨(val t.out:ℤ),t.cells+4*(w+1)⟩

theorem difference_int (w a b : ℕ) (ha : a < 2^w) (hb : b < 2^w) :
    (differenceInt w a b).value=(a:ℤ)-b ∧ (differenceInt w a b).cells ≤ 8*(w+1) := by
  let x := encode w a
  let y := encode w b
  let t := sub w x y false
  have lx : x.length ≤ w := (encode_length _ _).le
  have ly : y.length ≤ w := (encode_length _ _).le
  have vx : val x=a := encode_val _ _ ha
  have vy : val y=b := encode_val _ _ hb
  obtain ⟨hborrow,hout,hc⟩ := subtract_or_keep w x y lx ly
  rw [vx,vy] at hborrow hout
  change (t.carry=true ↔ a < b) at hborrow
  change (t.carry=false → val t.out=a-b) at hout
  change t.cells=w at hc
  by_cases h : a < b
  · let u := sub w y x false
    have hu := difference_ok w y x ly lx (by rw [vy,vx]; omega)
    change val u.out=val y-val x ∧ u.out.length=w ∧ u.cells=w at hu
    rw [vx,vy] at hu
    have branch : t.carry=true := hborrow.mpr h
    have eq : differenceInt w a b = ⟨-(val u.out:ℤ),t.cells+u.cells+4*(w+1)⟩ := by
      change (if t.carry then _ else _) = _
      rw [if_pos branch]
    rw [eq]
    change -(val u.out:ℤ)=(a:ℤ)-b ∧ t.cells+u.cells+4*(w+1) ≤ 8*(w+1)
    rw [hu.1,hu.2.2,hc]; omega
  · have branch : t.carry=false := by cases he : t.carry <;> simp_all
    have out := hout branch
    have eq : differenceInt w a b = ⟨(val t.out:ℤ),t.cells+4*(w+1)⟩ := by
      change (if t.carry then _ else _) = _
      rw [if_neg (by simp [branch] : ¬t.carry=true)]
    rw [eq]
    change (val t.out:ℤ)=(a:ℤ)-b ∧ t.cells+4*(w+1) ≤ 8*(w+1)
    rw [out,hc]; omega

def negate (v : Number) : Number := ⟨-v.value,v.cells⟩

def add (w : ℕ) : ℤ → ℤ → Number
  | .ofNat a,.ofNat b => naturalSum w a b
  | .negSucc a,.negSucc b => negate (naturalSum w (a+1) (b+1))
  | .ofNat a,.negSucc b => differenceInt w a (b+1)
  | .negSucc a,.ofNat b => differenceInt w b (a+1)

theorem signed_add (w : ℕ) (a b : ℤ) (h : a.natAbs+b.natAbs < 2^w) :
    (add w a b).value=a+b ∧ (add w a b).cells ≤ 8*(w+1) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact natural_sum w a b h
    | negSucc b =>
      change a+(b+1) < 2^w at h
      obtain ⟨he,hc⟩ := difference_int w a (b+1) (by omega) (by omega)
      exact ⟨by change (differenceInt w a (b+1)).value=(a:ℤ) + -((b+1:ℕ):ℤ); rw [he]; ring,hc⟩
  | negSucc a =>
    cases b with
    | ofNat b =>
      change a+1+b < 2^w at h
      obtain ⟨he,hc⟩ := difference_int w b (a+1) (by omega) (by omega)
      exact ⟨by change (differenceInt w b (a+1)).value= -((a+1:ℕ):ℤ)+(b:ℤ); rw [he]; ring,hc⟩
    | negSucc b =>
      have t := natural_sum w (a+1) (b+1) h
      exact ⟨by change -(naturalSum w (a+1) (b+1)).value=_; rw [t.1]; omega,t.2⟩

def multiply (w : ℕ) (a b : ℤ) : Number :=
  let t := product (2*w) w a.natAbs b.natAbs
  ⟨(a.sign*b.sign)*(t.value:ℤ),t.cells+4*(w+1)⟩

theorem signed_mul (w : ℕ) (a b : ℤ) (ha : a.natAbs < 2^w) (hb : b.natAbs < 2^w) :
    (multiply w a b).value=a*b ∧ (multiply w a b).cells ≤ 40*(w+1)^2 := by
  have h : a.natAbs*b.natAbs < 2^(2*w) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact (Nat.mul_le_mul_right _ ha.le).trans_lt (Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos _))
  obtain ⟨he,hc⟩ := multiplication (2*w) w a.natAbs b.natAbs ha h
  simp only [multiply,he,hc,Nat.cast_mul]
  constructor
  · rw [mul_mul_mul_comm,Int.sign_mul_natAbs,Int.sign_mul_natAbs]
  · nlinarith [Nat.zero_le w]

end UFL.SignedBinary
