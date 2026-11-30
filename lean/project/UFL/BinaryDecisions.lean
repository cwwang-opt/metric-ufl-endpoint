import UFL.RationalSetupCost
import UFL.ArrayChooser

/-! Word-bounded binary comparisons used by the physical pivot and bit chooser. -/
namespace UFL.BinaryDecisions
open UFL.ScoreBits UFL.RatHeight UFL.RationalTreeCost UFL.RationalWork

structure Result {α : Type*} (expected : α) (budget : ℕ) where
  value : α
  cells : ℕ
  correct : value=expected
  limited : cells ≤ budget

def leTest (w : ℕ) (x y : ℚ) (hx : ScoreBits.Fits x w) (hy : ScoreBits.Fits y w) :
    Result (decide (x ≤ y)) (allowance (w+1)) :=
  let r := RationalPrimitives.compare (w+1) x y
  let h := RationalPrimitives.comparison _ _ _ (strict_fits hx) (strict_fits hy)
  ⟨r.1,r.2,h.1,h.2⟩

def ltTest (w : ℕ) (x y : ℚ) (hx : ScoreBits.Fits x w) (hy : ScoreBits.Fits y w) :
    Result (decide (x < y)) (allowance (w+1)) :=
  let z := leTest w y x hy hx
  ⟨!z.value,z.cells,by rw [z.correct]; by_cases h : x < y <;> simp_all,z.limited⟩

def eqTest (w : ℕ) (x y : ℚ) (hx : ScoreBits.Fits x w) (hy : ScoreBits.Fits y w) :
    Result (decide (x=y)) (2*allowance (w+1)) :=
  let l := leTest w x y hx hy
  let r := leTest w y x hy hx
  ⟨l.value && r.value,l.cells+r.cells,by
    rw [l.correct,r.correct]; rcases lt_trichotomy x y with h|h|h
    · simp [h.le,not_le_of_gt h,h.ne]
    · simp [h]
    · simp [h.le,not_le_of_gt h,h.ne'],
   by simpa [two_mul] using Nat.add_le_add l.limited r.limited⟩

def pivotTest (w : ℕ) (pa pc ya yc : ℚ) (ha : ScoreBits.Fits pa w) (hc : ScoreBits.Fits pc w)
    (hl : ScoreBits.Fits ya w) (hr : ScoreBits.Fits yc w) :
    Result (decide (0 < pc ∧ (pa ≤ 0 ∨ yc < ya))) (3*allowance (w+1)) :=
  let p := ltTest w 0 pc (zero_b _) hc
  let a := leTest w pa 0 ha (zero_b _)
  let c := ltTest w yc ya hr hl
  ⟨p.value && (a.value || c.value),p.cells+a.cells+c.cells,by simp [p.correct,a.correct,c.correct],
   by have := p.limited; have := a.limited; have := c.limited; omega⟩

def bitTest (w : ℕ) (p l r : ℚ) (hp : ScoreBits.Fits p w) (hl : ScoreBits.Fits l w)
    (hr : ScoreBits.Fits r w) : Result (DeRand.selectBool p l r) (5*allowance (w+1)) :=
  let a := eqTest w p 0 hp (zero_b _)
  let b := eqTest w p 1 hp (one_b _)
  let c := ltTest w r l hr hl
  ⟨if a.value then false else if b.value then true else c.value,a.cells+b.cells+c.cells,
   by simp [a.correct,b.correct,c.correct,DeRand.selectBool],
   by have := a.limited; have := b.limited; have := c.limited; omega⟩

end UFL.BinaryDecisions
