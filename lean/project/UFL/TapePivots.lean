import UFL.ScoreTape

namespace UFL.TapePivots
open UFL.Controller UFL.BinaryChooser UFL.BinaryDecisions UFL.RunHeights UFL.ScoreBits UFL.BitTapeStore UFL.ArrayChooser

private theorem weight_b (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) (z : Option (Fin N)) :
    Fits (weight p u hp z).value (BinaryChooser.width M J u) := by
  rw [(weight p u hp z).correct]
  have h : Fits (p.s*p.g) (2*u) := by simpa [two_mul] using mul_fits hp.s hp.g
  have hn := UFL.RatHeight.nat_fits N N (Nat.le_of_lt Nat.lt_two_pow_self)
  cases z with
  | none => exact fits_mono (sub_fits fits_one (mul_fits hn h)) (by unfold BinaryChooser.width; omega)
  | some _ => exact fits_mono h (by unfold BinaryChooser.width; omega)

structure Eval (a : ℚ) (N J M u : ℕ) where
  value : ℚ
  binary : ℕ
  tapeTicks : ℕ
  correct : value=a
  limited : binary ≤ vectorBudget N u+scoreBudget N J M u
  storage : tapeTicks ≤ ScoreTape.lookupFee N J u
  fits : Fits value (BinaryChooser.width M J u)

@[noinline] def evaluate (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) (z : Option (Fin N)) :
    Eval (p.score z) N J M u := by
  let iv := initial p u hp z
  let res := ScoreTape.price p u M hp hN z iv.bits (boot iv.bits.array (2*u+1))
  have hh := score_fits p u M hp hN z _ iv.bits.bounded
  have hv : res.value=p.score z := res.correct.trans (congrArg (p.source z).value iv.correct)
  refine ⟨res.value,iv.cells+res.binary,res.ticks,hv,Nat.add_le_add iv.limited res.binary_le,res.ticks_le,?_⟩
  rw [res.correct]; exact fits_mono hh (by unfold BinaryChooser.width; omega)

structure Outcome (N : ℕ) where
  value : Option (Fin N)
  binary : ℕ
  tapeTicks : ℕ

@[noinline] def pair (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) (a c : Option (Fin N)) :
    Outcome N :=
  let wa := weight p u hp a
  let wc := weight p u hp c
  let va := evaluate p u M hp hN a
  let vc := evaluate p u M hp hN c
  let s := pivotTest (BinaryChooser.width M J u) wa.value wc.value va.value vc.value
    (weight_b p u M hp hN a) (weight_b p u M hp hN c) va.fits vc.fits
  ⟨if s.value then c else a,wa.cells+wc.cells+va.binary+vc.binary+s.cells,va.tapeTicks+vc.tapeTicks⟩

theorem pair_spec (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) (a c : Option (Fin N)) :
    let rr := pair p u M hp hN a c
    rr.value=p.improve a c ∧ rr.binary ≤ pivotBudget N J M u ∧ rr.tapeTicks ≤ 2*ScoreTape.lookupFee N J u := by
  let wa := weight p u hp a
  let wc := weight p u hp c
  let va := evaluate p u M hp hN a
  let vc := evaluate p u M hp hN c
  let s := pivotTest (BinaryChooser.width M J u) wa.value wc.value va.value vc.value
    (weight_b p u M hp hN a) (weight_b p u M hp hN c) va.fits vc.fits
  have hv : (if s.value then c else a)=p.improve a c := by
    rw [s.correct,wa.correct,wc.correct,va.correct,vc.correct]; simp [Data.improve]
  have h₁ := wa.limited
  have h₂ := wc.limited
  have h₃ := va.limited
  have h₄ := vc.limited
  have h₅ := s.limited
  have ha : wa.cells+wc.cells+va.binary+vc.binary+s.cells ≤ pivotBudget N J M u := by unfold pivotBudget; omega
  have hh := Nat.add_le_add va.storage vc.storage
  exact ⟨hv,ha,by change va.tapeTicks+vc.tapeTicks ≤ _; simpa only [two_mul] using hh⟩

def search (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) :
    List (Fin N) → Option (Fin N) → Outcome N
  | [],z => ⟨z,0,0⟩
  | i::is,z => let a := pair p u M hp hN z (some i); let t := search p u M hp hN is a.value
               ⟨t.value,a.binary+t.binary,a.tapeTicks+t.tapeTicks⟩

theorem search_spec (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) (is : List (Fin N))
    (z : Option (Fin N)) :
    let a := search p u M hp hN is z
    a.value=is.foldl (fun c i ↦ p.improve c (some i)) z ∧ a.binary ≤ is.length*pivotBudget N J M u ∧
    a.tapeTicks ≤ is.length*(2*ScoreTape.lookupFee N J u) := by
  induction is generalizing z with
  | nil => exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
  | cons i is ih =>
    let a := pair p u M hp hN z (some i)
    let t := search p u M hp hN is a.value
    have h := pair_spec p u M hp hN z (some i)
    obtain ⟨he,hb,hc⟩ := ih a.value
    refine ⟨?_,?_,?_⟩
    · change t.value=_; rw [he,show a.value=_ from h.1]; rfl
    · change a.binary+t.binary ≤ _
      simpa only [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm] using Nat.add_le_add h.2.1 hb
    · change a.tapeTicks+t.tapeTicks ≤ _
      simpa only [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm] using Nat.add_le_add h.2.2 hc

end UFL.TapePivots
