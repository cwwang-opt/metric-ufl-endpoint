import UFL.SignedBinary

namespace UFL.RationalWork
open UFL.BinaryWork UFL.BinaryProduct

structure Fields where
  num : ℤ
  den : ℕ
  cells : ℕ

def Fields.correct (s : Fields) (q : ℚ) : Prop := s.num=q.num ∧ s.den=q.den

def signedReduce (w : ℕ) (a : ℤ) (d : ℕ) : Fields :=
  let y := BinaryNormalize.reduce w a.natAbs d
  ⟨if a < 0 then -(y.num:ℤ) else (y.num:ℤ),y.den,y.cells+w+1⟩

theorem signed_reduce (w : ℕ) (a : ℤ) (d : ℕ) (hd : 0 < d)
    (ha : a.natAbs < 2^w) (hb : d < 2^w) :
    (signedReduce w a d).correct (Rat.normalize a d hd.ne') ∧
      (signedReduce w a d).cells ≤ BinaryNormalize.allowance w+w+1 := by
  obtain ⟨hn,hden,hc⟩ := BinaryNormalize.normalize w a.natAbs d hd ha hb
  refine ⟨?_,by dsimp [signedReduce]; omega⟩
  cases a with
  | ofNat n => simpa [Fields.correct,signedReduce,not_lt_of_ge (Int.natCast_nonneg n)] using And.intro hn hden
  | negSucc n =>
    have he : Rat.normalize (Int.negSucc n) d hd.ne' = -Rat.normalize ((n+1:ℕ):ℤ) d hd.ne' :=
      (Rat.neg_normalize ((n+1:ℕ):ℤ) d hd.ne').symm
    simp only [Fields.correct,signedReduce,he,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den]
    simp [Int.natAbs_negSucc] at hn hden ⊢
    exact ⟨hn,hden⟩

def Fits (q : ℚ) (w : ℕ) : Prop := q.num.natAbs < 2^w ∧ q.den < 2^w

private theorem norm_congr {a a' : ℤ} {d d' : ℕ} (ha : a=a') (hd : d=d')
    (hx : d≠0) (hy : d'≠0) : Rat.normalize a d hx = Rat.normalize a' d' hy := by
  subst a'; subst d'; rfl

theorem product_small {w a b : ℕ} (ha : a < 2^w) (hb : b < 2^w) : a*b < 2^(2*w) := by
  rw [Nat.two_mul,Nat.pow_add]
  exact (Nat.mul_le_mul_right _ ha.le).trans_lt (Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos _))

def denom (w : ℕ) (x y : ℚ) := product (2*w) w x.den y.den

theorem denominator {w : ℕ} {x y : ℚ} (hx : Fits x w) (hy : Fits y w) :
    (denom w x y).value=x.den*y.den ∧ (denom w x y).cells ≤ 40*(w+1)^2 := by
  obtain ⟨he,hc⟩ := multiplication (2*w) w x.den y.den hx.2 (product_small hx.2 hy.2)
  exact ⟨he,by unfold denom; rw [hc]; nlinarith [Nat.zero_le w]⟩

def allowance (w : ℕ) := BinaryNormalize.allowance (2*w+1)+200*(w+1)^2+32*(w+1)

/-- Canonical products with a fixed-width, binary Horner numerator and denominator. -/
def mul (w : ℕ) (x y : ℚ) : Fields :=
  let n := SignedBinary.multiply w x.num y.num
  let d := denom w x y
  let z := signedReduce (2*w+1) n.value d.value
  ⟨z.num,z.den,z.cells+n.cells+d.cells⟩

theorem multiply (w : ℕ) (x y : ℚ) (hx : Fits x w) (hy : Fits y w) :
    (mul w x y).correct (x*y) ∧ (mul w x y).cells ≤ allowance w := by
  let n := SignedBinary.multiply w x.num y.num
  let d := denom w x y
  let z := signedReduce (2*w+1) n.value d.value
  obtain ⟨hn,hc⟩ := SignedBinary.signed_mul w x.num y.num hx.1 hy.1
  obtain ⟨hd,he⟩ := denominator hx hy
  change n.value=x.num*y.num at hn
  change d.value=x.den*y.den at hd
  have h0 : 0 < d.value := hd ▸ Nat.mul_pos x.den_pos y.den_pos
  have hp : 0 < 2^(2*w) := Nat.two_pow_pos _
  have hN := product_small hx.1 hy.1
  have hD := product_small hx.2 hy.2
  have h₁ : n.value.natAbs < 2^(2*w+1) := by rw [hn,Int.natAbs_mul,pow_succ]; omega
  have h₂ : d.value < 2^(2*w+1) := by rw [hd,pow_succ]; omega
  obtain ⟨hval,hwork⟩ := signed_reduce (2*w+1) n.value d.value h0 h₁ h₂
  change z.correct _ at hval
  refine ⟨?_,?_⟩
  · change z.correct (x*y)
    have heq := (norm_congr hn hd h0.ne' (Nat.mul_ne_zero x.den_nz y.den_nz)).trans (Rat.mul_def x y).symm
    rwa [←heq]
  · change n.cells ≤ _ at hc
    change d.cells ≤ _ at he
    change z.cells ≤ _ at hwork
    change z.cells+n.cells+d.cells ≤ allowance w
    dsimp [allowance]; nlinarith [Nat.zero_le w]

def cross (w : ℕ) (x y : ℚ) := SignedBinary.multiply w x.num (y.den:ℤ)

theorem cross_spec {w : ℕ} {x y : ℚ} (hx : Fits x w) (hy : Fits y w) :
    (cross w x y).value=x.num*y.den ∧ (cross w x y).cells ≤ 40*(w+1)^2 ∧
      (cross w x y).value.natAbs < 2^(2*w) := by
  obtain ⟨he,hc⟩ := SignedBinary.signed_mul w x.num (y.den:ℤ) hx.1 hy.2
  refine ⟨he,hc,?_⟩
  simp only [cross,he,Int.natAbs_mul,Int.natAbs_natCast]
  exact product_small hx.1 hy.2

def add (w : ℕ) (x y : ℚ) : Fields :=
  let a := cross w x y
  let b := cross w y x
  let n := SignedBinary.add (2*w+1) a.value b.value
  let d := denom w x y
  let z := signedReduce (2*w+1) n.value d.value
  ⟨z.num,z.den,z.cells+a.cells+b.cells+n.cells+d.cells⟩

theorem addition (w : ℕ) (x y : ℚ) (hx : Fits x w) (hy : Fits y w) :
    (add w x y).correct (x+y) ∧ (add w x y).cells ≤ allowance w := by
  let a := cross w x y
  let b := cross w y x
  let n := SignedBinary.add (2*w+1) a.value b.value
  let d := denom w x y
  let z := signedReduce (2*w+1) n.value d.value
  obtain ⟨ha,ac,asize⟩ := cross_spec hx hy
  obtain ⟨hb,bc,bsize⟩ := cross_spec hy hx
  obtain ⟨hd,dc⟩ := denominator hx hy
  have hs : a.value.natAbs+b.value.natAbs < 2^(2*w+1) := by dsimp only [a,b]; rw [pow_succ]; omega
  obtain ⟨hn,nc⟩ := SignedBinary.signed_add (2*w+1) a.value b.value hs
  change n.value=a.value+b.value at hn
  have hN : n.value.natAbs < 2^(2*w+1) := by rw [hn]; exact (Int.natAbs_add_le ..).trans_lt hs
  have hp : d.value=x.den*y.den := hd
  have h0 : 0 < d.value := hp ▸ Nat.mul_pos x.den_pos y.den_pos
  have hD := product_small hx.2 hy.2
  have h₂ : d.value < 2^(2*w+1) := by rw [hp,pow_succ]; omega
  obtain ⟨hval,zc⟩ := signed_reduce (2*w+1) n.value d.value h0 hN h₂
  have hfinal : n.value=x.num*y.den+y.num*x.den := hn.trans (congrArg₂ (·+·) ha hb)
  change z.correct _ at hval
  refine ⟨?_,?_⟩
  · change z.correct (x+y)
    have heq := (norm_congr hfinal hp h0.ne' (Nat.mul_ne_zero x.den_nz y.den_nz)).trans (Rat.add_def x y).symm
    rwa [←heq]
  · change a.cells ≤ _ at ac
    change b.cells ≤ _ at bc
    change d.cells ≤ _ at dc
    change n.cells ≤ _ at nc
    change z.cells ≤ _ at zc
    change z.cells+a.cells+b.cells+n.cells+d.cells ≤ allowance w
    dsimp [allowance]; nlinarith [Nat.zero_le w]

end UFL.RationalWork
