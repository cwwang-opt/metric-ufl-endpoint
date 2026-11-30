import UFL.RowMoments
import UFL.TaperBits

/-! Binary heights of the actual signed rational scores produced by the fast
    conditional evaluator. Powers of two bound numerator magnitudes and positive
    denominators, including intermediate products before rational normalization. -/

namespace UFL.ScoreBits

open DeRand

def Fits (q : Rat) (b : Nat) : Prop := q.num.natAbs ≤ 2^b ∧ q.den ≤ 2^b

theorem fits_mono {q : Rat} {b c : Nat} (h : Fits q b) (hbc : b ≤ c) : Fits q c := by
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hbc
  exact ⟨Nat.le_trans h.1 hpow,Nat.le_trans h.2 hpow⟩

theorem fits_zero : Fits 0 0 := by unfold Fits; decide
theorem fits_one : Fits 1 0 := by unfold Fits; decide

private theorem quotient_abs (a : Int) (d : Nat) :
    (a / (a.natAbs.gcd d : Nat)).natAbs ≤ a.natAbs := by
  rw [Int.natAbs_ediv_of_dvd (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left ..))]
  exact Nat.div_le_self _ _

theorem mul_fits {x y : Rat} {b c : Nat} (hx : Fits x b) (hy : Fits y c) :
    Fits (x*y) (b+c) := by
  unfold Fits
  rw [Rat.num_mul,Rat.den_mul,Nat.pow_add]
  have hnum := quotient_abs (x.num*y.num) (x.den*y.den)
  constructor
  · exact Nat.le_trans hnum (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx.1 hy.1)
  · exact Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul hx.2 hy.2)

theorem add_fits {x y : Rat} {b c : Nat} (hx : Fits x b) (hy : Fits y c) :
    Fits (x+y) (b+c+1) := by
  unfold Fits
  rw [Rat.num_add,Rat.den_add,Nat.pow_succ,Nat.pow_add]
  have hh := quotient_abs (x.num*y.den+y.num*x.den) (x.den*y.den)
  have hn := Int.natAbs_add_le (x.num*y.den) (y.num*x.den)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hn
  have hxy := Nat.mul_le_mul hx.1 hy.2
  have hyx := Nat.mul_le_mul hy.1 hx.2
  rw [Nat.mul_comm (2^c) (2^b)] at hyx
  constructor
  · omega
  · exact Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (Nat.mul_le_mul hx.2 hy.2) (by omega))

theorem sub_fits {x y : Rat} {b c : Nat} (hx : Fits x b) (hy : Fits y c) :
    Fits (x-y) (b+c+1) := by
  rw [Rat.sub_eq_add_neg]
  apply add_fits hx
  change (-y.num).natAbs ≤ _ ∧ y.den ≤ _
  simpa [Fits] using hy

theorem linear_fits (v : Vector n) (xs : List (Weight n)) (b : Nat)
    (hv : ∀ i, Fits (v i) b) (hw : ∀ w ∈ xs, Fits w.2 b) :
    Fits (linearValue v xs) (xs.length*(2*b+1)) := by
  induction xs with
  | nil => simpa [linearValue] using fits_zero
  | cons w xs ih =>
    rcases w with ⟨i,c⟩
    have a := mul_fits (hw (i,c) (by simp)) (hv i)
    have t := ih (fun w h ↦ hw w (List.mem_cons_of_mem _ h))
    have sum := add_fits a t
    change Fits (c*v i+linearValue v xs) _
    apply fits_mono sum
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega

def SizedSites (xs : List (SiteCoeff n)) (b : Nat) : Prop :=
  ∀ t ∈ xs, Fits t.mass b ∧ Fits t.cost b

theorem diagonal_fits (v : Vector n) (xs : List (SiteCoeff n)) (b : Nat)
    (hv : ∀ i, Fits (v i) b) (hw : SizedSites xs b) :
    Fits (diagonal v xs) (xs.length*(4*b+2)) := by
  induction xs with
  | nil => simpa [diagonal] using fits_zero
  | cons w xs ih =>
    have hw' := hw w (by simp)
    have q := hv w.site
    have t := ih (fun z hz ↦ hw z (List.mem_cons_of_mem _ hz))
    have val := mul_fits (mul_fits (mul_fits hw'.1 hw'.2) q) (sub_fits fits_one q)
    apply fits_mono (add_fits val t)
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega

def rowBits (M b : Nat) : Nat := 5*b+4*(M*(2*b+1))+M*(4*b+2)+5

def SizedRow (r : AlignedRow n) (M b : Nat) : Prop :=
  r.sites.length ≤ M ∧ SizedSites r.sites b ∧ Fits r.intercept b ∧ Fits r.slope b ∧
    Fits r.backup b ∧ Fits r.tail b

theorem row_fits (r : AlignedRow n) (v : Vector n) (M b : Nat) (hr : SizedRow r M b)
    (hv : ∀ i, Fits (v i) b) : Fits (r.score v) (rowBits M b) := by
  obtain ⟨hlen,hw,hK,hB,hb,ht⟩ := hr
  have hy := linear_fits v (r.sites.map SiteCoeff.asMass) b hv (by
    intro t ht'; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht'; exact (hw u hu).1)
  have hV := linear_fits v (r.sites.map SiteCoeff.asCost) b hv (by
    intro t ht'; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht'; exact (hw u hu).2)
  have hD := diagonal_fits v r.sites b hv hw
  have k := add_fits (add_fits (add_fits hb (mul_fits hK hV)) (mul_fits (sub_fits ht hb) hy))
    (mul_fits hB (add_fits (mul_fits hy hV) hD))
  apply fits_mono k
  simp only [List.length_map,rowBits]
  have h₁ := Nat.mul_le_mul_right (2*b+1) hlen
  have h₂ := Nat.mul_le_mul_right (4*b+2) hlen
  omega

theorem rows_fits (v : Vector n) (rs : List (AlignedRow n)) (M b : Nat)
    (hr : ∀ r ∈ rs, SizedRow r M b) (hv : ∀ i, Fits (v i) b) :
    Fits (fastRows v rs) (rs.length*(rowBits M b+1)) := by
  induction rs with
  | nil => simpa [fastRows] using fits_zero
  | cons r rs ih =>
    have t := ih (fun r h ↦ hr r (List.mem_cons_of_mem _ h))
    apply fits_mono (add_fits (row_fits r v M b (hr r (by simp)) hv) t)
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega

theorem stage_fits (fee : Rat) (fees : List (Weight n)) (rs : List (AlignedRow n))
    (v : Vector n) (M b : Nat) (hf : Fits fee b) (hw : ∀ w ∈ fees, Fits w.2 b)
    (hr : ∀ r ∈ rs, SizedRow r M b) (hv : ∀ i, Fits (v i) b) :
    Fits (fastStage fee fees rs v)
      (b+fees.length*(2*b+1)+1+rs.length*(rowBits M b+1)+1) :=
  add_fits (add_fits hf (linear_fits v fees b hv hw)) (rows_fits v rs M b hr hv)

/-- Fixing a bit to zero or one cannot increase the common input height. -/
theorem set_fits (v : Vector n) (i : Fin n) (z : Bool) (b : Nat) (hv : ∀ j, Fits (v j) b) :
    ∀ j, Fits (setAt v i (bitVal z) j) b := by
  intro j
  by_cases he : j = i
  · subst j; cases z <;> simp only [setAt,bitVal,ite_true]
    · exact fits_mono fits_zero (Nat.zero_le _)
    · exact fits_mono fits_one (Nat.zero_le _)
  · simpa [setAt,he] using hv j

theorem from_fraction (u d b : Nat) (hd : d ≠ 0) (hu : u ≤ 2^b) (hden : d ≤ 2^b) :
    Fits (mkRat u d) b := by
  unfold Fits
  rw [←Rat.normalize_eq_mkRat hd,Rat.num_normalize,Rat.den_normalize]
  exact ⟨Nat.le_trans (quotient_abs u d) hu,Nat.le_trans (Nat.div_le_self _ _) hden⟩

/-- Concrete survival probability passed to the fast evaluator. The complement
    preserves the common denominator; no repeated rational division occurs. -/
def survival (a b : Nat) (r : TaperBits.Frac) (d : Nat) : Rat :=
  mkRat (TaperBits.denominator a r - TaperBits.numerator a b r d : Nat) (TaperBits.denominator a r)

theorem taper_survival_fits (a b d K B : Nat) (r : TaperBits.Frac) (hr : TaperBits.Cap K r)
    (ha : a ≤ K) (hb : b ≤ K) (hd : d ≤ K) (hK : K ≤ 2^B)
    (ha0 : a ≠ 0) (hden : r.den ≠ 0) : Fits (survival a b r d) (B*4) := by
  have hc := (TaperBits.clip_operands a b d K r hr ha hb hd).2.1
  have hp : K^4 ≤ 2^(B*4) := by simpa [Nat.pow_mul] using Nat.pow_le_pow_left hK 4
  apply from_fraction _ _ _ (Nat.mul_ne_zero ha0 hden) _ (Nat.le_trans hc hp)
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hc hp)

end UFL.ScoreBits
