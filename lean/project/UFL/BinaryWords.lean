import UFL.BinaryDivision
import Mathlib.Tactic.Linarith

namespace UFL.BinaryWords

def bit (b : Bool) : ℕ := if b then 1 else 0

def val : List Bool → ℕ
  | [] => 0
  | b :: xs => bit b+2*val xs

theorem bit_lt (b : Bool) : bit b < 2 := by cases b <;> decide

theorem val_lt (xs : List Bool) : val xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih => simp only [val,List.length_cons,pow_succ]; have := bit_lt b; omega

def encode : ℕ → ℕ → List Bool
  | 0,_ => []
  | k+1,n => decide (n%2=1) :: encode k (n/2)

theorem bit_parity (n : ℕ) : bit (decide (n%2=1)) = n%2 := by
  unfold bit; split <;> simp_all <;> omega

theorem encode_val (k n : ℕ) (hn : n < 2^k) : val (encode k n) = n := by
  induction k generalizing n with
  | zero => simp [pow_zero] at hn; simp [encode,val,hn]
  | succ k ih =>
    rw [pow_succ] at hn
    simp only [encode,val,bit_parity,ih (n/2) (by omega)]
    omega

def borrow (a b c : Bool) : Bool := decide (bit a < bit b + bit c)
def difference (a b c : Bool) : Bool := xor (xor a b) c

theorem cell (a b c : Bool) :
    bit (difference a b c)+bit b+bit c=bit a+2*bit (borrow a b c) := by
  cases a <;> cases b <;> cases c <;> decide

structure Result where
  out : List Bool
  carry : Bool
  cells : ℕ

/-- Fixed-width subtract-with-borrow. The count is incremented in the same branch that
reads the next pair of digits and writes one digit. Missing high bits read as zero. -/
def sub : ℕ → List Bool → List Bool → Bool → Result
  | 0,_,_,c => ⟨[],c,0⟩
  | k+1,x,y,c =>
    let a := x.headD false
    let b := y.headD false
    let t := sub k x.tail y.tail (borrow a b c)
    ⟨difference a b c :: t.out,t.carry,t.cells+1⟩

theorem split_word (xs : List Bool) : bit (xs.headD false)+2*val xs.tail=val xs := by
  cases xs <;> rfl

theorem sub_spec (k : ℕ) (x y : List Bool) (c : Bool) (hx : x.length ≤ k) (hy : y.length ≤ k) :
    let t := sub k x y c
    t.cells=k ∧ t.out.length=k ∧ val t.out+val y+bit c=val x+2^k*bit t.carry := by
  induction k generalizing x y c with
  | zero =>
    have h₁ : x=[] := List.length_eq_zero_iff.mp (by omega)
    have h₂ : y=[] := List.length_eq_zero_iff.mp (by omega)
    simp [h₁,h₂,sub,val]
  | succ k ih =>
    let a := x.headD false
    let b := y.headD false
    let t := sub k x.tail y.tail (borrow a b c)
    obtain ⟨h₁,h₂,h₃⟩ := ih x.tail y.tail (borrow a b c)
      (by simp only [List.length_tail]; omega) (by simp only [List.length_tail]; omega)
    change t.cells+1=k+1 ∧ (difference a b c::t.out).length=k+1 ∧ _
    refine ⟨congrArg (·+1) h₁,congrArg (·+1) h₂,?_⟩
    change bit (difference a b c)+2*val t.out+val y+bit c=val x+2^(k+1)*bit t.carry
    change val t.out+val y.tail+bit (borrow a b c)=val x.tail+2^k*bit t.carry at h₃
    have h₄ := cell a b c
    have h₅ : bit a+2*val x.tail=val x := split_word x
    have h₆ : bit b+2*val y.tail=val y := split_word y
    rw [pow_succ]
    nlinarith only [h₃,h₄,h₅,h₆]

theorem subtract_or_keep (w : ℕ) (x y : List Bool) (hx : x.length ≤ w) (hy : y.length ≤ w) :
    let t := sub w x y false
    (t.carry=true ↔ val x < val y) ∧
      (t.carry=false → val t.out=val x-val y) ∧ t.cells=w := by
  let t := sub w x y false
  obtain ⟨hc,hl,he⟩ := sub_spec w x y false hx hy
  change t.cells=w at hc
  change t.out.length=w at hl
  change val t.out+val y+0=val x+2^w*bit t.carry at he
  have hr : val t.out < 2^w := by rw [←hl]; exact val_lt _
  change (t.carry=true ↔ val x < val y) ∧ (t.carry=false → val t.out=val x-val y) ∧ t.cells=w
  refine ⟨?_,?_,hc⟩
  · cases hz : t.carry <;> simp [hz,bit] at he ⊢ <;> omega
  · intro h
    simp [h,bit] at he
    omega

end UFL.BinaryWords
