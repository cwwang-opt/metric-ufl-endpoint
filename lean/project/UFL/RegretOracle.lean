import UFL.RegretProgram
import UFL.RegretEnergy

namespace UFL.Regret
open Finset
variable {m n : ℕ}

def cost (D : Data m n) (x : Fin n → Fin m → ℚ) (y : Fin m → ℚ) : ℚ :=
  (∑ i, D.fee i * y i) + ∑ j, ∑ i, D.dist j i * x j i

def moveCost (D : Data m n) (a : Move m n) : ℚ :=
  cost D (fun j i => bit a.dest j i) (fun i => a.y i)

def raw (D : Data m n) (s : Counts m n) : ℚ :=
  cost D (fun j i => s.assigned j i) (fun i => s.opened i)

def energy (s : Counts m n) : ℚ := ∑ j, ∑ i, (s.weight j i : ℚ)^2

def dot (s : Counts m n) (a : Move m n) : ℚ :=
  ∑ j, ∑ i, (s.weight j i : ℚ) * ((bit a.dest j i : ℚ) - a.y i)

theorem price_identity (D : Data m n) (μ : ℕ) (s : Counts m n) (a : Move m n) :
    μ*moveCost D a + D.B*dot s a =
    (∑ i, sitePrice D μ s i * a.y i) + ∑ j, price D μ s j (a.dest j) := by
  have row (j : Fin n) :
      price D μ s j (a.dest j) =
        ∑ i, price D μ s j i * (bit a.dest j i : ℚ) := by
    simp [bit]
  simp_rw [row]
  simp only [moveCost,cost,dot,sitePrice,price,mul_add,mul_sub,add_mul,sub_mul,
    Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc]
  rw [sum_comm (f := fun i j => D.B * ((s.weight j i : ℚ) * (a.y i : ℚ)))]
  ring

def Comparable (D : Data m n) (a : Move m n) : Prop :=
  (∀ j, a.dest j ∈ arcs D j) ∧
  (∀ i, a.y i ≤ 1 ∧ (0 < a.y i → D.fee i ≤ D.B)) ∧
  (∀ j i, bit a.dest j i ≤ a.y i)

theorem least_score (D : Data m n) (μ : ℕ) (s : Counts m n) (a : Move m n)
    (ha : Comparable D a) :
    μ * moveCost D (move D μ s) + D.B * dot s (move D μ s)
      ≤ μ * moveCost D a + D.B * dot s a := by
  rw [price_identity,price_identity]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    obtain ⟨hy,haFee⟩ := ha.2.1 i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy with h|h
    · simp only [move,cache_apply,h,Nat.cast_zero,mul_zero]
      split <;> rename_i h'
      · simpa using h'.2
      · simp
    · have hf := haFee (by omega)
      simp only [move,cache_apply,h,Nat.cast_one,mul_one,hf,true_and]
      split <;> rename_i h'
      · simp
      · simpa using le_of_lt (lt_of_not_ge h')
  · exact sum_le_sum (fun j _ => (dest_spec D μ s j).2 _ (ha.1 j))

theorem one_round (D : Data m n) (hB : 0 ≤ D.B) (μ : ℕ) (s : Counts m n)
    (a : Move m n) (ha : Comparable D a) :
    D.B*energy (update s (move D μ s)) + 2*μ*moveCost D (move D μ s)
      ≤ D.B*energy s + 2*μ*moveCost D a + D.B*(m*n) := by
  let v := move D μ s
  have hsq : energy (update s v) ≤ energy s + 2*dot s v + m*n := by
    trans ∑ j, ∑ i, ((s.weight j i : ℚ)^2 +
      2 * (s.weight j i : ℚ) * ((bit v.dest j i : ℚ) - v.y i) + 1)
    · apply sum_le_sum; intro j _
      apply sum_le_sum; intro i _
      simpa [energy,update] using coordinate_square (s.weight j i)
        (bit v.dest j i) (v.y i) (bit_le ..) (y_le D μ s i)
    · simp [energy,dot,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,mul_comm (n:ℚ)]
  have hdot : dot s a ≤ 0 := by
    apply sum_nonpos; intro j _; apply sum_nonpos; intro i _
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    exact sub_nonpos.mpr (by exact_mod_cast ha.2.2 j i)
  have hh := least_score D μ s a ha
  change (μ:ℚ)*moveCost D v + D.B * dot s v ≤ _ at hh
  have he := mul_le_mul_of_nonneg_left hsq hB
  have hz := mul_nonpos_of_nonneg_of_nonpos hB hdot
  change D.B*energy (update s v) + 2*μ*moveCost D v ≤ _
  linarith

theorem raw_update (D : Data m n) (s : Counts m n) (a : Move m n) :
    raw D (update s a) = raw D s + moveCost D a := by
  simp [raw,moveCost,cost,update,Finset.sum_add_distrib,mul_add]; ring

theorem total (D : Data m n) (hB : 0 ≤ D.B) (μ t : ℕ)
    (a : Move m n) (ha : Comparable D a) :
    D.B*energy (run D μ t) + 2*μ*raw D (run D μ t)
      ≤ t*(2*μ*moveCost D a+D.B*(m*n)) := by
  apply telescope (fun k => energy (run D μ k)) (fun k => raw D (run D μ k))
  · simp [run,energy,zero]
  · simp [run,raw,cost,zero]
  · intro k
    simp only [run,raw_update,add_sub_cancel_left]
    exact one_round D hB μ _ a ha

end UFL.Regret
