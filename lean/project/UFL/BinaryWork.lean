import UFL.BinaryWords

namespace UFL.BinaryWork
open UFL.BinaryWords

theorem encode_length (w n : ℕ) : (encode w n).length=w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [encode,ih]

structure DivResult where
  quot : ℕ
  rem : ℕ
  cells : ℕ

/-- Long division using the digitwise subtract-and-borrow machine. The cell charge
covers the two fixed-length binary encodings, the subtraction, the output traversal,
and the quotient/remainder shifts, each with a linear full-width allowance. -/
def divide (w d : ℕ) : ℕ → ℕ → DivResult
  | 0,_ => ⟨0,0,0⟩
  | k+1,n =>
    let t := divide w d k (n/2)
    let a := 2*t.rem+n%2
    let u := sub (w+1) (encode (w+1) a) (encode (w+1) d) false
    let charge := t.cells+u.cells+8*(w+1)+8
    if u.carry then ⟨2*t.quot,a,charge⟩ else ⟨2*t.quot+1,val u.out,charge⟩

def passCost (w : ℕ) := 9*(w+1)+8

theorem division (w d k n : ℕ) (hd : 0 < d) (hw : d < 2^w) (hn : n < 2^k) :
    let t := divide w d k n
    (t.quot,t.rem)=UFL.BinaryDivision.divide d k n ∧ t.cells=k*passCost w := by
  induction k generalizing n with
  | zero => simp [divide,UFL.BinaryDivision.divide]
  | succ k ih =>
    have hb : n/2 < 2^k := by rw [pow_succ] at hn; omega
    let t := divide w d k (n/2)
    let a := 2*t.rem+n%2
    obtain ⟨he,hc⟩ := ih _ hb
    change (t.quot,t.rem)=_ at he
    change t.cells=k*passCost w at hc
    have hr : t.rem < d := by
      have hh := UFL.BinaryDivision.division_spec d hd k (n/2) hb
      rw [←he] at hh
      exact hh.2
    have ha : a < 2^(w+1) := by dsimp [a]; rw [pow_succ]; omega
    have hg : d < 2^(w+1) := by rw [pow_succ]; omega
    let X := encode (w+1) a
    let Y := encode (w+1) d
    let u := sub (w+1) X Y false
    obtain ⟨hborrow,hout,hcells⟩ := subtract_or_keep (w+1) X Y
      (encode_length _ _).le (encode_length _ _).le
    have hX : val X=a := encode_val _ _ ha
    have hY : val Y=d := encode_val _ _ hg
    change (u.carry=true ↔ val X < val Y) at hborrow
    change (u.carry=false → val u.out=val X-val Y) at hout
    change u.cells=w+1 at hcells
    rw [hX,hY] at hborrow hout
    simp only [divide,UFL.BinaryDivision.divide,←he]
    change (let charge := t.cells+u.cells+8*(w+1)+8
            let next : DivResult := if u.carry then ⟨2*t.quot,a,charge⟩ else ⟨2*t.quot+1,val u.out,charge⟩
            (next.quot,next.rem) = (if d ≤ a then (2*t.quot+1,a-d) else (2*t.quot,a)) ∧
              next.cells=(k+1)*passCost w)
    have hcharge : t.cells+u.cells+8*(w+1)+8=(k+1)*passCost w := by rw [hc,hcells]; unfold passCost; ring
    by_cases h : a < d
    · simp [hborrow.mpr h,not_le.mpr h,hcharge]
    · have hf : u.carry=false := by cases hh : u.carry <;> simp_all
      simp [hf,hout hf,le_of_not_gt h,hcharge]

structure GCDResult where
  value : ℕ
  cells : ℕ

def gcd (w : ℕ) : ℕ → ℕ → ℕ → GCDResult
  | 0,a,_ => ⟨a,0⟩
  | k+1,a,b =>
    if b=0 then ⟨a,w+1⟩ else
      let u := divide w b w a
      if u.rem=0 then ⟨b,u.cells+2*(w+1)⟩ else
        let v := divide w u.rem w b
        let t := gcd w k u.rem v.rem
        ⟨t.value,t.cells+u.cells+v.cells+2*(w+1)⟩

def pairCost (w : ℕ) := 2*w*passCost w+2*(w+1)

theorem gcd_cost (w k a b : ℕ) (ha : a < 2^w) (hb : b < 2^w) (hf : b < 2^k) :
    let t := gcd w k a b
    t.value=a.gcd b ∧ t.cells ≤ k*pairCost w := by
  induction k generalizing a b with
  | zero =>
    have hz : b=0 := by simpa using hf
    simp [gcd,hz]
  | succ k ih =>
    have hpair : pairCost w = w*passCost w+w*passCost w+2*(w+1) := by unfold pairCost; ring
    by_cases h₀ : b=0
    · rw [gcd,if_pos h₀]
      refine ⟨by simp [h₀],?_⟩
      change w+1 ≤ (k+1)*pairCost w
      rw [Nat.succ_mul k (pairCost w),hpair]; omega
    · let u := divide w b w a
      obtain ⟨he,hc⟩ := division w b w a (Nat.pos_of_ne_zero h₀) hb ha
      rw [BinaryDivision.outputs b (Nat.pos_of_ne_zero h₀) w a ha] at he
      have hu : u.rem=a%b := congrArg Prod.snd he
      have hr : u.rem < b := hu ▸ Nat.mod_lt _ (Nat.pos_of_ne_zero h₀)
      have hg : a.gcd b=b.gcd u.rem := by rw [hu,Nat.gcd_comm a b,Nat.gcd_rec b a,Nat.gcd_comm]
      change u.cells=w*passCost w at hc
      rw [gcd,if_neg h₀]
      by_cases hz : u.rem=0
      · simp only [show (divide w b w a).rem=0 from hz,if_pos,←hg]
        change b=a.gcd b ∧ u.cells+2*(w+1) ≤ _
        rw [hg,hz,Nat.gcd_zero_right,hc,Nat.succ_mul k (pairCost w),hpair]
        simp only [true_and]; omega
      · let v := divide w u.rem w b
        obtain ⟨ve,vc⟩ := division w u.rem w b (Nat.pos_of_ne_zero hz) (hr.trans hb) hb
        rw [BinaryDivision.outputs _ (Nat.pos_of_ne_zero hz) w b hb] at ve
        have hv : v.rem=b%u.rem := congrArg Prod.snd ve
        have hl := BinaryDivision.half b u.rem (Nat.pos_of_ne_zero hz) hr
        have ht : v.rem < 2^k := by rw [hv]; rw [pow_succ] at hf; omega
        obtain ⟨vg,vb⟩ := ih u.rem v.rem (hr.trans hb) (hv ▸ (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)).trans (hr.trans hb)) ht
        rw [if_neg (show (divide w b w a).rem≠0 from hz)]
        change (gcd w k u.rem v.rem).value=a.gcd b ∧
          (gcd w k u.rem v.rem).cells+u.cells+v.cells+2*(w+1) ≤ _
        refine ⟨?_,?_⟩
        · rw [vg,hg,hv,Nat.gcd_comm b u.rem,Nat.gcd_rec u.rem b,Nat.gcd_comm]
        · change v.cells=w*passCost w at vc
          rw [hc,vc,Nat.succ_mul k (pairCost w)]
          rw [hpair] at vb ⊢
          omega

end UFL.BinaryWork
