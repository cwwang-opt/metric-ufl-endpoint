import UFL.BinaryWork

namespace UFL.BinaryProduct
open UFL.BinaryWords UFL.BinaryWork

theorem ones (w : ℕ) : val (List.replicate w true)+1=2^w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [List.replicate_succ,val,pow_succ]; change 1+2*val _+1=_; omega

theorem difference_ok (w : ℕ) (x y : List Bool) (hx : x.length ≤ w) (hy : y.length ≤ w)
    (h : val y ≤ val x) : let v := sub w x y false
    val v.out=val x-val y ∧ v.out.length=w ∧ v.cells=w := by
  let v := sub w x y false
  obtain ⟨hb,hd,hc⟩ := subtract_or_keep w x y hx hy
  have hf : v.carry=false := by
    cases he : v.carry with
    | false => rfl
    | true => exact False.elim ((not_lt_of_ge h) (hb.mp he))
  exact ⟨hd hf,(sub_spec w x y false hx hy).2.1,hc⟩

/-- Three linear subtract-with-borrow passes implement fixed-width addition. -/
def plus (w : ℕ) (x y : List Bool) : Result :=
  let z := List.replicate w true
  let a := sub w z x false
  let b := sub w a.out y false
  let c := sub w z b.out false
  ⟨c.out,c.carry,a.cells+b.cells+c.cells⟩

theorem addition (w : ℕ) (x y : List Bool) (hx : x.length ≤ w) (hy : y.length ≤ w)
    (h : val x+val y < 2^w) : let t := plus w x y
    val t.out=val x+val y ∧ t.out.length=w ∧ t.cells=3*w := by
  let z := List.replicate w true
  let a := sub w z x false
  let b := sub w a.out y false
  let c := sub w z b.out false
  have hz : val z+1=2^w := ones w
  have hl : z.length ≤ w := by simp [z]
  have ha : val a.out=val z-val x ∧ a.out.length=w ∧ a.cells=w := difference_ok w z x hl hx (by omega)
  have hb : val b.out=val a.out-val y ∧ b.out.length=w ∧ b.cells=w := difference_ok w a.out y ha.2.1.le hy (by omega)
  have hc : val c.out=val z-val b.out ∧ c.out.length=w ∧ c.cells=w := difference_ok w z b.out hl hb.2.1.le (by omega)
  change val c.out=val x+val y ∧ c.out.length=w ∧ a.cells+b.cells+c.cells=3*w
  exact ⟨by omega,hc.2.1,by omega⟩

/-- Binary Horner multiplication. No multiplication of the input integers is executed. -/
def product (w : ℕ) : ℕ → ℕ → ℕ → GCDResult
  | 0,_,_ => ⟨0,0⟩
  | k+1,a,b =>
    let t := product w k (a/2) b
    let x := 2*t.value
    let y := if a%2=1 then b else 0
    let u := plus w (encode w x) (encode w y)
    ⟨val u.out,t.cells+u.cells+8*(w+1)⟩

theorem multiplication (w k a b : ℕ) (hn : a < 2^k) (hw : a*b < 2^w) :
    let t := product w k a b
    t.value=a*b ∧ t.cells=k*(3*w+8*(w+1)) := by
  induction k generalizing a with
  | zero =>
    have hz : a=0 := by simpa using hn
    simp [hz,product]
  | succ k ih =>
    let t := product w k (a/2) b
    have hb : a/2 < 2^k := by rw [pow_succ] at hn; omega
    obtain ⟨he,hc⟩ := ih (a/2) hb ((Nat.mul_le_mul_right b (by omega : a/2 ≤ a)).trans_lt hw)
    change t.value=(a/2)*b at he
    change t.cells=k*(3*w+8*(w+1)) at hc
    let y := if a%2=1 then b else 0
    have hy : y=(a%2)*b := by
      by_cases hp : a%2=1
      · simp [y,hp]
      · simp [y,hp,show a%2=0 by omega]
    have hs : 2*t.value+y=a*b := calc
      _ = (2*(a/2)+a%2)*b := by rw [he,hy]; ring
      _ = a*b := congrArg (·*b) (by omega)
    have hx : 2*t.value < 2^w := by omega
    have hyw : y < 2^w := by omega
    have add := addition w (encode w (2*t.value)) (encode w y) (encode_length _ _).le (encode_length _ _).le
      (by rw [encode_val _ _ hx,encode_val _ _ hyw,hs]; exact hw)
    rw [encode_val _ _ hx,encode_val _ _ hyw,hs] at add
    change val (plus w (encode w (2*t.value)) (encode w y)).out=a*b ∧
        t.cells+(plus w (encode w (2*t.value)) (encode w y)).cells+8*(w+1)=(k+1)*(3*w+8*(w+1))
    exact ⟨add.1,by rw [hc,add.2.2]; ring⟩

end UFL.BinaryProduct
