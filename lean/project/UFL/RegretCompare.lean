import UFL.RegretOracle

namespace UFL.Regret
open Finset
variable {m n : ℕ}

structure Fraction (m n : ℕ) where
  x : Fin n → Fin m → ℚ
  y : Fin m → ℚ

def Feasible (z : Fraction m n) : Prop :=
  (∀ j, ∑ i, z.x j i = 1) ∧ (∀ i, 0 ≤ z.y i ∧ z.y i ≤ 1) ∧
  (∀ j i, 0 ≤ z.x j i ∧ z.x j i ≤ z.y i)

def extract (s : Counts m n) (t : ℕ) : Fraction m n where
  x := cache (fun j => cache (fun i => (s.assigned j i : ℚ) / t))
  y := cache (fun i => (repaired s i : ℚ) / t)

def candidate (D : Data m n) : Fraction m n := extract (run D (charge m n) (horizon m n)) (horizon m n)

theorem extract_feasible (D : Data m n) (μ t : ℕ) (ht : 0 < t) :
    Feasible (extract (run D μ t) t) := by
  have htr : 0 < (t:ℚ) := by exact_mod_cast ht
  obtain ⟨_,_,hr⟩ := count_inv D μ t
  simp only [Feasible,extract,cache_apply]
  refine ⟨fun j => ?_,fun i => ⟨by positivity,?_⟩,fun j i => ⟨by positivity,?_⟩⟩
  · rw [← sum_div]
    have h : ∑ i, ((run D μ t).assigned j i : ℚ) = t := by exact_mod_cast hr j
    rw [h,div_self (ne_of_gt htr)]
  · apply (div_le_one htr).2
    exact_mod_cast (repaired_bounds D μ t i).1
  · apply div_le_div_of_nonneg_right _ htr.le
    exact_mod_cast (repaired_bounds D μ t i).2 j

theorem candidate_feasible (D : Data m n) : Feasible (candidate D) :=
  extract_feasible _ _ _ (schedule m n).2.2.1

theorem raw_nonneg (D : Data m n) (hf : ∀ i, 0 ≤ D.fee i)
    (hd : ∀ j i, 0 ≤ D.dist j i) (s : Counts m n) : 0 ≤ raw D s := by
  apply add_nonneg
  · exact sum_nonneg (fun i _ => mul_nonneg (hf i) (Nat.cast_nonneg _))
  · exact sum_nonneg (fun j _ => sum_nonneg (fun i _ => mul_nonneg (hd j i) (Nat.cast_nonneg _)))

theorem single_energy (s : Counts m n) (j : Fin n) (i : Fin m) :
    (s.weight j i : ℚ)^2 ≤ energy s := by
  apply (single_le_sum (fun i _ => sq_nonneg (s.weight j i : ℚ)) (mem_univ i)).trans
  exact single_le_sum (fun j _ => sum_nonneg (fun i _ => sq_nonneg (s.weight j i : ℚ))) (mem_univ j)

theorem repair_fee (D : Data m n) (hf : ∀ i, 0 ≤ D.fee i)
    (hd : ∀ j i, 0 ≤ D.dist j i) (hB : 0 ≤ D.B) (μ t W : ℕ)
    (hw : ∀ j i, (run D μ t).weight j i ≤ W) :
    ∑ i, D.fee i * (repaired (run D μ t) i : ℚ) ≤
    (∑ i, D.fee i * ((run D μ t).opened i : ℚ)) + m * D.B * W := by
  let s := run D μ t
  have hh (i : Fin m) : D.fee i * (repaired s i : ℚ) ≤ D.fee i*(s.opened i : ℚ) + D.B*W := by
    by_cases hl : D.fee i ≤ D.B
    · have hcnt : repaired s i ≤ s.opened i + W := by
        apply max_le (by omega)
        apply Finset.sup_le
        intro j _
        exact ((count_inv D μ t).1 j i).2.2.trans (Nat.add_le_add_left (hw j i) _)
      have hh' : (repaired s i : ℚ) ≤ (s.opened i : ℚ) + W := by exact_mod_cast hcnt
      have h1 := mul_le_mul_of_nonneg_left hh' (hf i)
      have h2 := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg W : (0:ℚ) ≤ W)
      linarith
    · obtain ⟨ho,hx⟩ := expensive_zero D hd μ t i (lt_of_not_ge hl)
      change s.opened i = 0 at ho
      change ∀ j, s.assigned j i = 0 at hx
      have hr : repaired s i = 0 := by simp [repaired,ho,hx]
      rw [hr,ho]; simp; positivity
  have h := sum_le_sum (fun i (_ : i ∈ univ) => hh i)
  simpa [sum_add_distrib,mul_assoc,s] using h

theorem compare_candidate (D : Data m n) (hf : ∀ i, 0 ≤ D.fee i)
    (hd : ∀ j i, 0 ≤ D.dist j i) (hB : 0 < D.B) (a : Move m n)
    (ha : Comparable D a) (hOB : moveCost D a ≤ D.B)
    (hBO : D.B ≤ n * moveCost D a) :
    cost D (candidate D).x (candidate D).y ≤
      (1 + 1/(1000*(m+1))) * moveCost D a := by
  let μ := charge m n
  let t := horizon m n
  let W := cap m n
  let q := precision m n
  let s := run D μ t
  let O := moveCost D a
  obtain ⟨hμ,hq,ht,hTW,hschedule⟩ := schedule m n
  have hh := total D hB.le μ t a ha
  have ht' : 0 < (t:ℚ) := by exact_mod_cast ht
  have hμ' : 0 < (μ:ℚ) := by exact_mod_cast hμ
  have hq' : 0 < (q:ℚ) := by exact_mod_cast hq
  have hw (j : Fin n) (i : Fin m) : s.weight j i ≤ W := by
    have hh' : (s.weight j i : ℚ) ≤ W := coordinate_cap hB hμ'.le hOB
      (raw_nonneg D hf hd s) ht'.le (Nat.cast_nonneg _) (single_energy s j i) hh hTW
    exact_mod_cast hh'
  have hr := repair_fee D hf hd hB.le μ t W hw
  have he : 0 ≤ energy s := by apply sum_nonneg; intro j _; apply sum_nonneg; intro i _; positivity
  have hRaw : raw D s / t ≤ O + D.B*((m:ℚ)*n/(2*μ)) := by
    apply (div_le_iff₀ ht').2
    field_simp
    have hpos := mul_nonneg hB.le he
    change D.B*energy s + 2*μ*raw D s ≤ (t:ℚ)*(2*μ*O + D.B*((m:ℚ)*n)) at hh
    nlinarith only [hh,hpos]
  have hext : cost D (candidate D).x (candidate D).y ≤
      raw D s / t + (m:ℚ)*D.B*W/t := by
    change cost D (extract s t).x (extract s t).y ≤ _
    simp only [cost,extract,cache_apply,raw,mul_div_assoc',← sum_div,← add_div]
    apply div_le_div_of_nonneg_right _ ht'.le
    change _ ≤ (∑ i, D.fee i*(s.opened i : ℚ)) + _ + _
    linarith
  have htq : (t:ℚ) = (W:ℚ)*q := by simp [t,horizon,W,q]
  have hW' : (W:ℚ) ≠ 0 := by
    intro h
    rw [h,zero_mul] at htq
    exact (ne_of_gt ht') htq
  have hwq : (m:ℚ)*D.B*W/t = D.B*(m/q) := by
    rw [htq]; field_simp [hW',ne_of_gt hq']
  let e : ℚ := (m:ℚ)*n/(2*μ) + m/q
  have he' : 0 ≤ e := add_nonneg
    (div_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)) (mul_nonneg (by norm_num) hμ'.le))
    (div_nonneg (Nat.cast_nonneg m) hq'.le)
  have hO : 0 ≤ O := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n : (0:ℚ) ≤ n) hn.le
    change D.B ≤ (n:ℚ)*O at hBO; linarith
  calc
    _ ≤ O+D.B*e := by rw [hwq] at hext; dsimp [e]; linarith
    _ ≤ O + ((n:ℚ)*O)*e := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hBO he')
    _ = O + ((n:ℚ)*e)*O := by ring
    _ ≤ O + (1/(1000*((m:ℚ)+1)))*O := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hschedule hO)
    _ = _ := by ring

end UFL.Regret
