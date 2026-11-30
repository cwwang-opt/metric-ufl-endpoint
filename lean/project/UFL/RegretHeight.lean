import UFL.RegretInput
import UFL.RatHeight

namespace UFL.Regret
open Finset UFL.RatHeight UFL.ScoreBits
variable {m n : ℕ}

theorem horizon_polynomial (m n : ℕ) :
    horizon m n ≤ 20001*10000^2*((m+1)*(n+1))^6 := by
  let u := (m+1)*(n+1)
  have hu : 0 < u := Nat.mul_pos (by omega) (by omega)
  have hm : m+1 ≤ u := by dsimp [u]; nlinarith
  have hmn : m*n+1 ≤ u := by dsimp [u]; nlinarith
  have hμ : charge m n ≤ 10000*u^2 := by
    calc
      _ = (m*n+1)*(10000*u) := by dsimp [charge,scale,u]; ring
      _ ≤ u*(10000*u) := Nat.mul_le_mul_right _ hmn
      _ = _ := by ring
  have hq : precision m n ≤ 10000*u^2 := by
    calc
      _ = (m+1)*(10000*u) := by dsimp [precision,scale,u]; ring
      _ ≤ u*(10000*u) := Nat.mul_le_mul_right _ hm
      _ = _ := by ring
  have hb : m*n+1+2*charge m n ≤ 20001*u^2 := by
    nlinarith [Nat.mul_le_mul_left u (show 1 ≤ u by omega)]
  calc
    _ = (m*n+1+2*charge m n)*(precision m n)^2 := by dsimp [horizon,cap]; ring
    _ ≤ 20001*u^2*(10000*u^2)^2 := Nat.mul_le_mul hb (Nat.pow_le_pow_left hq _)
    _ = _ := by change _ = 20001*10000^2*u^6; ring

def intBits (k : ℕ) := k.log2+1

private theorem nat_size (k k₀ : ℕ) (hk : k ≤ k₀) : Fits (k:ℚ) (intBits k₀) := by
  apply nat_fits
  by_cases he : k₀ = 0
  · subst k₀; exact hk.trans (Nat.zero_le _)
  · exact hk.trans (Nat.le_of_lt ((Nat.log2_lt he).1 (Nat.lt_succ_self _)))

def budgetBits (n b : ℕ) := n*(b+b+1+1)

theorem input_budget_bits (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (a : Fin n → Fin m)
    (b : ℕ) (hf : ∀ i, Fits (f i) b) (hd : ∀ j i, Fits (d j i) b) :
    Fits (budget f d a) (budgetBits n b) := by
  simpa [budget,budgetBits] using sum_fits (univ : Finset (Fin n))
    (fun j => f (a j)+d j (a j)) _ (fun j _ => add_fits (hf _) (hd _ _))

theorem score_bits (D : Data m n) (b c μ k : ℕ)
    (hf : ∀ i, Fits (D.fee i) b) (hd : ∀ j i, Fits (D.dist j i) b) (hB : Fits D.B c) :
    let s := run D μ k
    (∀ j i, Fits (price D μ s j i) ((intBits μ+b)+(c+intBits k)+1)) ∧
    (∀ i, Fits (sitePrice D μ s i) ((intBits μ+b)+(c+n*(intBits k+1))+1)) := by
  let s := run D μ k
  have hw (j : Fin n) (i : Fin m) : Fits (s.weight j i : ℚ) (intBits k) :=
    nat_size _ _ ((count_inv D μ k).1 j i).1
  have hμ := nat_size μ μ (le_refl _)
  refine ⟨fun j i => add_fits (mul_fits hμ (hd j i)) (mul_fits hB (hw j i)),fun i => ?_⟩
  have hs : Fits (∑ j, (s.weight j i : ℚ)) (n*(intBits k+1)) := by
    simpa using sum_fits (univ : Finset (Fin n)) (fun j => (s.weight j i : ℚ)) (intBits k) (fun j _ => hw j i)
  exact sub_fits (mul_fits hμ (hf i)) (mul_fits hB hs)

theorem extract_bits (D : Data m n) (μ t : ℕ) :
    let z := extract (run D μ t) t
    (∀ j i, Fits (z.x j i) (intBits t+intBits t)) ∧ ∀ i, Fits (z.y i) (intBits t+intBits t) := by
  simp only [extract,cache_apply]
  have ht := nat_size t t (le_refl _)
  exact ⟨fun j i => div_fits (nat_size _ _ ((count_inv D μ t).1 j i).2.1) ht,
    fun i => div_fits (nat_size _ _ (repaired_bounds D μ t i).1) ht⟩

theorem cost_bits (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (z : Fraction m n) (b c : ℕ)
    (hf : ∀ i, Fits (f i) b) (hd : ∀ j i, Fits (d j i) b)
    (hx : ∀ j i, Fits (z.x j i) c) (hy : ∀ i, Fits (z.y i) c) :
    Fits (fractionalCost f d z) (m*(b+c+1) + n*(m*(b+c+1)+1)+1) := by
  have h₁ : Fits (∑ i, f i*z.y i) (m*(b+c+1)) := by
    simpa using sum_fits univ _ _ (fun i _ => mul_fits (hf i) (hy i))
  have h₂ (j : Fin n) : Fits (∑ i, d j i*z.x j i) (m*(b+c+1)) := by
    simpa using sum_fits univ _ _ (fun i _ => mul_fits (hd j i) (hx j i))
  have h₃ : Fits (∑ j, ∑ i, d j i*z.x j i) (n*(m*(b+c+1)+1)) := by
    simpa using sum_fits univ _ _ (fun j _ => h₂ j)
  exact add_fits h₁ h₃

end UFL.Regret
