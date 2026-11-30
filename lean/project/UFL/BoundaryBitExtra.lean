import UFL.PreparingMeter
import UFL.BinaryWork
import UFL.RatHeight

/-! Digitwise simulation of the rational ceiling in the preprocessing copy counter. -/
namespace UFL.BoundaryBitExtra

def ceilPass (w : ℕ) (x : ℚ) : ℕ × ℕ :=
  let t := BinaryWork.divide w x.den w x.num.natAbs
  (t.quot + (if t.rem = 0 then 0 else 1), t.cells + 2*(w+1))

theorem ceilPass_spec (w : ℕ) (x : ℚ) (hx : 0 ≤ x)
    (hn : x.num.natAbs < 2^w) (hd : x.den < 2^w) :
    ceilPass w x = (⌈x⌉₊, w*BinaryWork.passCost w + 2*(w+1)) := by
  let t := BinaryWork.divide w x.den w x.num.natAbs
  obtain ⟨ht,hc⟩ := BinaryWork.division w x.den w x.num.natAbs x.den_pos hd hn
  change (t.quot,t.rem)=_ at ht
  change t.cells=w*BinaryWork.passCost w at hc
  have hdiv := BinaryDivision.division_spec x.den x.den_pos w x.num.natAbs hn
  rw [←ht] at hdiv
  obtain ⟨he,hr⟩ := hdiv
  change t.quot*x.den+t.rem=x.num.natAbs at he
  change t.rem<x.den at hr
  have hnI : (x.num.natAbs:ℤ) = x.num := by
    have hpos := Rat.num_nonneg.mpr hx
    cases h:x.num with
    | ofNat a => simp
    | negSucc a => rw [h] at hpos; omega
  have hnQ : (x.num.natAbs:ℚ)=(x.num:ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) hnI
  have dpos : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have enc : (x.num:ℚ)/x.den = x := x.num_div_den
  have mulEq := (div_eq_iff dpos.ne').mp enc
  have dec : (t.quot:ℚ)*x.den+t.rem=(x.num.natAbs:ℚ) := by exact_mod_cast he
  have rep : x = (t.quot:ℚ)+(t.rem:ℚ)/x.den := by
    rw [hnQ,mulEq] at dec
    field_simp [dpos.ne']; linarith
  change (t.quot + (if t.rem=0 then 0 else 1),t.cells+2*(w+1))=_
  rw [hc]
  by_cases hz : t.rem=0
  · simp [hz] at rep
    simp [hz,rep]
  · have pos : 0 < (t.rem:ℚ)/x.den :=
      div_pos (by exact_mod_cast Nat.pos_of_ne_zero hz) dpos
    have frac : (t.rem:ℚ)/x.den < 1 := (div_lt_one dpos).mpr (by exact_mod_cast hr)
    have lower : (t.quot:ℚ) < x := by linarith
    have upper : x ≤ ((t.quot+1:ℕ):ℚ) := by push_cast; linarith
    have ceiling : ⌈x⌉₊=t.quot+1 :=
      Nat.le_antisymm (Nat.ceil_le.mpr upper) (Nat.succ_le_of_lt (Nat.lt_ceil.mpr lower))
    simp [hz,ceiling]

def copyWidth (b c e : ℕ) := b+(c+1)+e+1

theorem copy_operand {u y : ℚ} {D b c e : ℕ}
    (hy : ScoreBits.Fits y b) (hu : ScoreBits.Fits u c) (hD : ScoreBits.Fits (D:ℚ) e) :
    ScoreBits.Fits (Grid.inflated u y*D) (b+(c+1)+e) := by
  apply ScoreBits.mul_fits _ hD
  have hs : ScoreBits.Fits (1-u) (c+1) := by simpa using ScoreBits.sub_fits ScoreBits.fits_one hu
  unfold Grid.inflated
  by_cases h : (1:ℚ) ≤ y/(1-u)
  · rw [min_eq_left h]; exact ScoreBits.fits_mono ScoreBits.fits_one (Nat.zero_le _)
  · rw [min_eq_right (le_of_not_ge h)]; exact RatHeight.div_fits hy hs

/-- This computes the value of the same branch as the preprocessing routine.
The counter covers the division, the zero scan and the quotient increment. -/
def copyPass {m : ℕ} (w D : ℕ) (u τ : ℚ) (y : Fin m → ℚ) (i : Fin m) : ℕ × ℕ :=
  if τ ≤ y i then ceilPass w (Grid.inflated u (y i)*D) else (0,0)

theorem copyPass_spec {m D b c e : ℕ} {u τ : ℚ} {y : Fin m → ℚ} (i : Fin m)
    (huy : u ≤ 1) (hzy : 0 ≤ y i)
    (hy : ScoreBits.Fits (y i) b) (hu : ScoreBits.Fits u c) (hD : ScoreBits.Fits (D:ℚ) e) :
    let w := copyWidth b c e
    (copyPass w D u τ y i).1=(BoundaryPrepare.copyCount D u τ y i).value ∧
      (copyPass w D u τ y i).2 ≤ w*BinaryWork.passCost w+2*(w+1) := by
  let w := copyWidth b c e
  let x := Grid.inflated u (y i)*D
  have hz : 0 ≤ x := mul_nonneg (le_min (by norm_num) (div_nonneg hzy (sub_nonneg.mpr huy))) (Nat.cast_nonneg _)
  have h := copy_operand hy hu hD
  have hpow : 2^(b+(c+1)+e) < 2^w := by
    dsimp [w,copyWidth]; rw [pow_succ]; have := Nat.two_pow_pos (b+(c+1)+e); omega
  have hs := ceilPass_spec w x hz (lt_of_le_of_lt h.1 hpow) (lt_of_le_of_lt h.2 hpow)
  by_cases ha : τ ≤ y i
  · simp [copyPass,BoundaryPrepare.copyCount,BoundaryMeter.call,ha,w,x,hs]
  · simp [copyPass,BoundaryPrepare.copyCount,BoundaryMeter.call,ha]

theorem tie_code_lt {m D : ℕ} (i : Fin m × Fin D) : ExecPrepare.code i < m*D :=
  (finProdFinEquiv i).isLt

theorem natBits (k : ℕ) : ScoreBits.Fits (k:ℚ) (Nat.log2 k+1) := by
  apply RatHeight.nat_fits
  by_cases hz : k=0
  · simp [hz]
  · exact ((Nat.log2_lt hz).1 (Nat.lt_succ_self _)).le

def prepareWidth (m b : ℕ) :=
  copyWidth b ((PrepParams.inverse m).log2+1) ((ExecPipeline.gridSize m).log2+1)

theorem prepareCopy_spec {m n b : ℕ} (p : RationalProblem.Instance m n) (hm : 0 < m)
    (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hb : ∀ i, ScoreBits.Fits (v (.inl i)) b) (i : Fin m) :
    let w := prepareWidth m b
    let u := ExecPipeline.eps m
    let D := ExecPipeline.gridSize m
    let run := copyPass w D u (u/m) (fun a => v (.inl a)) i
    run.1=((PreparingMeter.copies p v).get i).value ∧
      run.2 ≤ w*BinaryWork.passCost w+2*(w+1) := by
  have hU : ScoreBits.Fits (ExecPipeline.eps m) ((PrepParams.inverse m).log2+1) := by
    simpa only [ExecPipeline.eps,one_div] using RatHeight.inv_fits (natBits (PrepParams.inverse m))
  have h := copyPass_spec (τ := ExecPipeline.eps m/m) (y := fun a => v (.inl a)) i
    (PrepParams.parameters m hm).2.2.1.le (hv.1 _) (hb i) hU (natBits (ExecPipeline.gridSize m))
  simpa only [prepareWidth,PreparingMeter.copies,Vector.get_eq_getElem,Vector.getElem_ofFn] using h

#print axioms prepareCopy_spec

end UFL.BoundaryBitExtra
