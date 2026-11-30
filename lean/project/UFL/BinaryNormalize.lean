import UFL.BinaryWork
import Mathlib.Data.Rat.Defs

namespace UFL.BinaryNormalize
open UFL.BinaryWork

structure Output where
  num : ℕ
  den : ℕ
  cells : ℕ

def reduce (w a b : ℕ) : Output :=
  let g := gcd w w a b
  let x := divide w g.value w a
  let y := divide w g.value w b
  ⟨x.quot,y.quot,g.cells+x.cells+y.cells⟩

def allowance (w : ℕ) := w*pairCost w+2*(w*passCost w)

/-- Canonical positive numerator and denominator fields agree with Lean's rational
normalization, including a zero numerator. The sign is stored separately. -/
theorem normalize (w a b : ℕ) (hd : 0 < b) (ha : a < 2^w) (hb : b < 2^w) :
    let q := Rat.normalize (a:ℤ) b hd.ne'
    let out := reduce w a b
    (out.num:ℤ)=q.num ∧ out.den=q.den ∧ out.cells ≤ allowance w := by
  let g := gcd w w a b
  obtain ⟨he,hc⟩ := gcd_cost w w a b ha hb hb
  change g.value=a.gcd b at he
  change g.cells ≤ w*pairCost w at hc
  have hg : 0 < g.value := he ▸ Nat.gcd_pos_of_pos_right a hd
  have hw : g.value < 2^w := he ▸ (Nat.gcd_le_right a hd).trans_lt hb
  let x := divide w g.value w a
  let y := divide w g.value w b
  obtain ⟨xe,xc⟩ := division w g.value w a hg hw ha
  obtain ⟨ye,yc⟩ := division w g.value w b hg hw hb
  rw [BinaryDivision.outputs g.value hg w a ha] at xe
  rw [BinaryDivision.outputs g.value hg w b hb] at ye
  have xq : x.quot=a/g.value := congrArg Prod.fst xe
  have yq : y.quot=b/g.value := congrArg Prod.fst ye
  change (x.quot:ℤ)=(Rat.normalize (a:ℤ) b hd.ne').num ∧
    y.quot=(Rat.normalize (a:ℤ) b hd.ne').den ∧ g.cells+x.cells+y.cells ≤ allowance w
  refine ⟨?_,?_,?_⟩
  · rw [xq,he,Rat.num_normalize]; rfl
  · rw [yq,he,Rat.den_normalize]; rfl
  · change x.cells=w*passCost w at xc
    change y.cells=w*passCost w at yc
    unfold allowance; omega

end UFL.BinaryNormalize
