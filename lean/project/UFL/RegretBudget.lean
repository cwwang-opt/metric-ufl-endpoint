import UFL.RegretWork
import UFL.RegretHeight

namespace UFL.Regret
open Finset UFL.RatHeight UFL.ScoreBits
variable {m n : ℕ}

def outputBits (m n : ℕ) := 2*intBits (horizon m n)
def objectiveBits (m n b c : ℕ) := m*(b+c+1)+n*(m*(b+c+1)+1)+1
def rowBitsBound (m n b : ℕ) :=
  (charge m n+1+b)+(budgetBits n b+(horizon m n+1))+1
def siteBitsBound (m n b : ℕ) :=
  (charge m n+1+b)+(budgetBits n b+n*(horizon m n+2))+1
def wordBound (m n b : ℕ) :=
  budgetBits n b + rowBitsBound m n b + siteBitsBound m n b + outputBits m n +
    objectiveBits m n b (outputBits m n) + (2*b+2) + (horizon m n+2)

def prefixCost (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (z : Fraction m n)
    (S : Finset (Fin m)) (J : Finset (Fin n)) (E : Fin n → Finset (Fin m)) :=
  (∑ i ∈ S, f i*z.y i) + ∑ j ∈ J, ∑ i ∈ E j, d j i*z.x j i

def PrefixFits (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (z : Fraction m n) (H : ℕ) :=
  ∀ S J E, Fits (prefixCost f d z S J E) H

theorem counter_height (x cap : ℕ) (h : x ≤ cap) : Fits (x:ℚ) (intBits cap) := by
  apply nat_fits
  by_cases hz : cap = 0
  · subst cap; exact h.trans (Nat.zero_le _)
  · exact h.trans ((Nat.log2_lt hz).1 (Nat.lt_succ_self _)).le

theorem integral_bits (S : Finset (Fin m)) (a : Fin n → Fin m) (c : ℕ) :
    (∀ j i, Fits ((integralFraction S a).x j i) c) ∧
    ∀ i, Fits ((integralFraction S a).y i) c := by
  constructor
  · intro j i
    by_cases h : a j = i
    · simpa [integralFraction,bit,h] using one_b c
    · simpa [integralFraction,bit,h] using zero_b c
  · intro i
    by_cases h : i ∈ S
    · simpa [integralFraction,h] using one_b c
    · simpa [integralFraction,h] using zero_b c

theorem solve_bits (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ j i, 0 ≤ d j i) (i₀ : Fin m) :
    let z := solve f d hf hd i₀
    (∀ j i, Fits (z.x j i) (outputBits m n)) ∧ ∀ i, Fits (z.y i) (outputBits m n) := by
  let D := mkData f d hf hd i₀
  let S := univ.image D.base
  have hb := integral_bits S D.base (outputBits m n)
  have hv := extract_bits D (charge m n) (horizon m n)
  rw [show intBits (horizon m n)+intBits (horizon m n) = outputBits m n by unfold outputBits; omega] at hv
  let P (z : Fraction m n) := (∀ j i, Fits (z.x j i) (outputBits m n)) ∧
    ∀ i, Fits (z.y i) (outputBits m n)
  let z := integralFraction S D.base
  let c := candidate D
  change P (if 0 < D.B then (if fractionalCost f d c ≤ fractionalCost f d z then c else z) else z)
  split
  · split
    · exact hv
    · exact hb
  · exact hb

theorem cost_prefix (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (z : Fraction m n)
    (S : Finset (Fin m)) (J : Finset (Fin n)) (E : Fin n → Finset (Fin m)) (b c : ℕ)
    (hf : ∀ i, Fits (f i) b) (hd : ∀ j i, Fits (d j i) b)
    (hx : ∀ j i, Fits (z.x j i) c) (hy : ∀ i, Fits (z.y i) c) :
    Fits ((∑ i ∈ S, f i*z.y i) + ∑ j ∈ J, ∑ i ∈ E j, d j i*z.x j i) (objectiveBits m n b c) := by
  have hs : S.card ≤ m := by simpa using card_le_univ S
  have hj : J.card ≤ n := by simpa using card_le_univ J
  have hrow (j : Fin n) : Fits (∑ i ∈ E j, d j i*z.x j i) (m*(b+c+1)) := by
    have hj' : (E j).card ≤ m := by simpa using card_le_univ (E j)
    exact fits_mono (sum_fits (E j) _ _ (fun i _ => mul_fits (hd j i) (hx j i)))
      (Nat.mul_le_mul_right _ hj')
  exact add_fits (fits_mono (sum_fits S _ _ (fun i _ => mul_fits (hf i) (hy i)))
    (Nat.mul_le_mul_right _ hs))
    (fits_mono (sum_fits J _ _ (fun j _ => hrow j)) (Nat.mul_le_mul_right _ hj))

theorem budget_prefix (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (a : Fin n → Fin m)
    (J : Finset (Fin n)) (b : ℕ) (hf : ∀ i, Fits (f i) b) (hd : ∀ j i, Fits (d j i) b) :
    Fits (∑ j ∈ J, (f (a j)+d j (a j))) (budgetBits n b) := by
  have hj : J.card ≤ n := by simpa using card_le_univ J
  exact fits_mono (sum_fits J _ _ (fun j _ => add_fits (hf _) (hd _ _))) (Nat.mul_le_mul_right _ hj)

theorem weight_prefix (D : Data m n) (b k : ℕ) (hk : k ≤ horizon m n)
    (hB : Fits D.B (budgetBits n b)) (i : Fin m) (J : Finset (Fin n)) :
    let s := run D (charge m n) k
    let p := ∑ j ∈ J, (s.weight j i : ℚ)
    Fits p (wordBound m n b) ∧ Fits (D.B*p) (wordBound m n b) := by
  let s := run D (charge m n) k
  have hw (j : Fin n) : Fits (s.weight j i : ℚ) (horizon m n+1) := by
    exact fits_mono (counter_height _ k ((count_inv D _ k).1 j i).1)
      (Nat.add_le_add_right ((Nat.log2_le_self k).trans hk) 1)
  have hj : J.card ≤ n := by simpa using card_le_univ J
  have hp : Fits (∑ j ∈ J, (s.weight j i : ℚ)) (n*(horizon m n+2)) := by
    apply fits_mono (sum_fits J _ _ (fun j _ => hw j))
    exact Nat.mul_le_mul_right _ hj
  exact ⟨fits_mono hp (by unfold wordBound siteBitsBound; omega),
    fits_mono (mul_fits hB hp) (by unfold wordBound siteBitsBound; omega)⟩

theorem binary_comparator (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ j i, 0 ≤ d j i) (i₀ : Fin m) (b : ℕ)
    (hfb : ∀ i, Fits (f i) b) (hdb : ∀ j i, Fits (d j i) b) :
    let D := mkData f d hf hd i₀
    let out := measuredSolve f d hf hd i₀
    let H := wordBound m n b
    out.1 = solve f d hf hd i₀ ∧ out.2 ≤ workBudget m n ∧
    Fits (out.2:ℚ) (intBits (workBudget m n)) ∧ Feasible out.1 ∧
    (∀ S a, (∀ j, a j ∈ S) → fractionalCost f d out.1 ≤
      (1+1/(1000*((m:ℚ)+1)))*integralCost f d S a) ∧
    Fits D.B H ∧
    (∀ J, Fits (∑ j ∈ J, (f (D.base j)+d j (D.base j))) H) ∧
    (∀ k ≤ horizon m n, let s := run D (charge m n) k
      (∀ j i, Fits (price D (charge m n) s j i) H) ∧
      (∀ i, Fits (sitePrice D (charge m n) s i) H) ∧
      (∀ i J, let p := ∑ j ∈ J, (s.weight j i : ℚ); Fits p H ∧ Fits (D.B*p) H)) ∧
    (∀ j i, Fits (out.1.x j i) (outputBits m n)) ∧ (∀ i, Fits (out.1.y i) (outputBits m n)) ∧
    PrefixFits f d out.1 H ∧ PrefixFits f d (candidate D) H ∧
    PrefixFits f d (integralFraction (univ.image D.base) D.base) H := by
  let D := mkData f d hf hd i₀
  have hB : Fits D.B (budgetBits n b) := input_budget_bits f d D.base b hfb hdb
  obtain ⟨hout,hops⟩ := measuredSolve_spec f d hf hd i₀
  obtain ⟨hv,hc⟩ := solve_spec f d hf hd i₀
  obtain ⟨hx,hy⟩ := solve_bits f d hf hd i₀
  have hpref (z : Fraction m n) (hx' : ∀ j i, Fits (z.x j i) (outputBits m n))
      (hy' : ∀ i, Fits (z.y i) (outputBits m n)) : PrefixFits f d z (wordBound m n b) := by
    intro S J E
    apply fits_mono (cost_prefix f d _ S J E b (outputBits m n) hfb hdb hx' hy')
    unfold wordBound; omega
  have hcand := extract_bits D (charge m n) (horizon m n)
  rw [show intBits (horizon m n)+intBits (horizon m n) = outputBits m n by unfold outputBits; omega] at hcand
  have hbase := integral_bits (univ.image D.base) D.base (outputBits m n)
  dsimp only
  rw [hout]
  refine ⟨rfl,hops,counter_height _ _ hops,hv,hc,fits_mono hB (by unfold wordBound; omega),
    fun J => fits_mono (budget_prefix f d D.base J b hfb hdb) (by unfold wordBound; omega),?_,hx,hy,
    hpref _ hx hy,hpref (candidate D) hcand.1 hcand.2,hpref _ hbase.1 hbase.2⟩
  · intro k hk
    obtain ⟨hp,hs⟩ := score_bits D b (budgetBits n b) (charge m n) k hfb hdb hB
    have hμ : intBits (charge m n) ≤ charge m n+1 := Nat.add_le_add_right (Nat.log2_le_self _) 1
    have hkb : intBits k ≤ horizon m n+1 := Nat.add_le_add_right ((Nat.log2_le_self k).trans hk) 1
    have hkn : n*(intBits k+1) ≤ n*(horizon m n+2) := Nat.mul_le_mul_left n (by omega)
    refine ⟨?_,?_,fun i J => weight_prefix D b k hk hB i J⟩
    · intro j i; apply fits_mono (hp j i); unfold wordBound rowBitsBound; omega
    · intro i; apply fits_mono (hs i); unfold wordBound siteBitsBound; omega

#print axioms binary_comparator

private def zeroSample := measuredSolve (m:=1) (n:=1) (fun _ => 0) (fun _ _ => 0)
  (by intros; norm_num) (by intros; norm_num) 0

#guard zeroSample.1.x 0 0 == 1 && zeroSample.1.y 0 == 1 && zeroSample.2 == 81

private def smallF (i : Fin 2) : ℚ := if i=0 then 1 else 2
private def smallD (j i : Fin 2) : ℚ := if j=i then 0 else 3
private def sampleData : Data 2 2 :=
  ⟨smallF,smallD,4,id,by intro j; fin_cases j <;> norm_num [smallF,smallD]⟩
private def smallRun := meterLoop sampleData 4 3 zero 0

#guard smallRun.1.weight 0 0 == 1 && smallRun.1.weight 1 1 == 2 && smallRun.2 == 1128

end UFL.Regret
