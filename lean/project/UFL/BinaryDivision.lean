import Mathlib.Data.Nat.GCD.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

namespace UFL.BinaryDivision

/-- One pass from the high bit to the low bit. The input is read by binary shifts. -/
def divide (d : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | k+1, n =>
    let t := divide d k (n/2)
    let w := 2*t.2+n%2
    if d ≤ w then (2*t.1+1,w-d) else (2*t.1,w)

theorem division_spec (d : ℕ) (hd : 0 < d) (k n : ℕ) (hn : n < 2^k) :
    (divide d k n).1*d+(divide d k n).2=n ∧ (divide d k n).2 < d := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have he : n=0 := by omega
    simp [he,divide,hd]
  | succ k ih =>
    rw [pow_succ] at hn
    let t := divide d k (n/2)
    have ht : t.1*d+t.2=n/2 ∧ t.2 < d := ih _ (by omega)
    let w := 2*t.2+n%2
    have hw : w < 2*d := by dsimp [w]; omega
    let u : ℕ × ℕ := if d ≤ w then (2*t.1+1,w-d) else (2*t.1,w)
    change u.1*d + u.2 = n ∧ u.2 < d
    by_cases h : d ≤ w
    · simp only [u,if_pos h,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
      dsimp only [w] at hw h ⊢
      omega
    · simp only [u,if_neg h,Nat.mul_assoc]
      dsimp only [w] at h ⊢
      omega

theorem outputs (d : ℕ) (hd : 0 < d) (k n : ℕ) (hn : n < 2^k) :
    divide d k n = (n/d,n%d) := by
  obtain ⟨he,hr⟩ := division_spec d hd k n hn
  let t := divide d k n
  change t.1*d+t.2=n at he
  change t.2 < d at hr
  apply Prod.ext
  · change t.1=n/d
    rw [←he,Nat.add_comm,Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt hr,zero_add]
  · change t.2=n%d
    rw [←he,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]

/-- The second Euclidean remainder is at most half the original divisor. -/
theorem half (b r : ℕ) (hr : 0 < r) (h : r < b) : 2*(b%r) ≤ b := by
  by_cases hsmall : 2*r ≤ b
  · have hm := Nat.mod_lt b hr
    omega
  · rw [Nat.mod_eq_sub_mod h.le,Nat.mod_eq_of_lt (by omega : b-r < r)]
    omega

/-- The GCD is evaluated with at most two full-width passes per fuel unit. -/
def gcdPass (width : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k+1, a, b =>
    if b=0 then a else
      let r := (divide b width a).2
      if r=0 then b else gcdPass width k r (divide r width b).2

theorem gcd_pass (width k a b : ℕ) (ha : a < 2^width) (hb : b < 2^width) (hf : b < 2^k) :
    gcdPass width k a b = Nat.gcd a b := by
  induction k generalizing a b with
  | zero =>
    simp only [pow_zero] at hf
    have hz : b=0 := by omega
    simp [gcdPass,hz]
  | succ k ih =>
    by_cases hz : b=0
    · simp [gcdPass,hz]
    · let r := a%b
      have hbp : 0 < b := Nat.pos_of_ne_zero hz
      have hr : r < b := Nat.mod_lt _ hbp
      have hg : Nat.gcd a b=Nat.gcd b r := by rw [Nat.gcd_comm a b,Nat.gcd_rec b a,Nat.gcd_comm]
      rw [gcdPass,if_neg hz,outputs b hbp width a ha,hg]
      change (if r=0 then b else gcdPass width k r (divide r width b).2)=Nat.gcd b r
      by_cases hr0 : r=0
      · simp [hr0]
      · have hrp := Nat.pos_of_ne_zero hr0
        have hh := half b r hrp hr
        rw [if_neg hr0,outputs r hrp width b hb,ih r (b%r) (hr.trans hb)
          ((Nat.mod_lt _ hrp).trans (hr.trans hb)) (by rw [pow_succ] at hf; omega)]
        rw [Nat.gcd_comm b r,Nat.gcd_rec r b,Nat.gcd_comm]

end UFL.BinaryDivision
