import UFL.RegretCompare

namespace UFL.Regret
open Finset
variable {m n : ℕ}

def fractionalCost (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (z : Fraction m n) : ℚ :=
  (∑ i, f i*z.y i) + ∑ j, ∑ i, d j i*z.x j i

def integralCost (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (S : Finset (Fin m)) (a : Fin n → Fin m) : ℚ :=
  (∑ i ∈ S, f i) + ∑ j, d j (a j)

def intMove (S : Finset (Fin m)) (a : Fin n → Fin m) : Move m n :=
  ⟨a,fun i => if i ∈ S then 1 else 0⟩

def integralFraction (S : Finset (Fin m)) (a : Fin n → Fin m) : Fraction m n :=
  ⟨fun j i => bit a j i,fun i => if i ∈ S then 1 else 0⟩

theorem integral_feasible (S : Finset (Fin m)) (a : Fin n → Fin m) (ha : ∀ j, a j ∈ S) :
    Feasible (integralFraction S a) := by
  refine ⟨fun j => ?_,fun i => ?_,fun j i => ?_⟩
  · simp [integralFraction,bit]
  · by_cases h : i ∈ S <;> simp [integralFraction,h]
  · by_cases he : a j = i
    · subst i; simp [integralFraction,bit,ha]
    · by_cases h : i ∈ S <;> simp [integralFraction,bit,he,h]

theorem integral_fraction_cost (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (S : Finset (Fin m)) (a : Fin n → Fin m) :
    fractionalCost f d (integralFraction S a) = integralCost f d S a := by
  simp [fractionalCost,integralFraction,integralCost,bit,Finset.sum_ite_mem]

theorem int_move_cost (D : Data m n) (S : Finset (Fin m)) (a : Fin n → Fin m) :
    moveCost D (intMove S a) = integralCost D.fee D.dist S a := by
  calc
    _ = fractionalCost D.fee D.dist (integralFraction S a) := by
      apply congrArg (fun p : ℚ => p + ∑ j, ∑ i, D.dist j i * (bit a j i : ℚ))
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ S <;> simp [intMove,integralFraction,h]
    _ = _ := integral_fraction_cost _ _ _ _

def individual (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (i₀ : Fin m) : Fin n → Fin m :=
  cache (fun j => UFL.ExecSelect.argmin (fun i => f i + d j i) Fin.val Fin.val_injective
    univ ⟨i₀,mem_univ _⟩)

theorem individual_min (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (i₀ : Fin m)
    (j : Fin n) (i : Fin m) :
    f (individual f d i₀ j)+d j (individual f d i₀ j) ≤ f i+d j i := by
  simpa [individual] using (UFL.ExecSelect.argmin_spec (fun i => f i + d j i) Fin.val
    Fin.val_injective univ ⟨i₀,mem_univ _⟩).2 i (mem_univ _)

def budget (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (b : Fin n → Fin m) : ℚ :=
  ∑ j, (f (b j) + d j (b j))

def mkData (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ j i, 0 ≤ d j i) (i₀ : Fin m) : Data m n :=
  let b := individual f d i₀
  ⟨f,d,budget f d b,b,fun j =>
    single_le_sum (fun k _ => add_nonneg (hf (b k)) (hd k (b k))) (mem_univ j)⟩

theorem pair_le (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ j i, 0 ≤ d j i)
    (S : Finset (Fin m)) (a : Fin n → Fin m) (ha : ∀ j, a j ∈ S) (j : Fin n) :
    f (a j)+d j (a j) ≤ integralCost f d S a :=
  add_le_add (single_le_sum (fun i _ => hf i) (ha j))
    (single_le_sum (fun k _ => hd k (a k)) (mem_univ j))

theorem budget_bound (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ j i, 0 ≤ d j i) (i₀ : Fin m)
    (S : Finset (Fin m)) (a : Fin n → Fin m) (ha : ∀ j, a j ∈ S) :
    (mkData f d hf hd i₀).B ≤ n * integralCost f d S a := by
  calc
    _ ≤ ∑ j : Fin n, integralCost f d S a := sum_le_sum fun j _ =>
      (individual_min f d i₀ j (a j)).trans (pair_le f d hf hd S a ha j)
    _ = _ := by simp

theorem baseline_cost (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (hf : ∀ i, 0 ≤ f i)
    (b : Fin n → Fin m) :
    integralCost f d (univ.image b) b ≤ budget f d b := by
  simp only [integralCost,budget,sum_add_distrib]
  exact add_le_add (sum_image_le_of_nonneg (fun i _ => hf i)) (le_refl _)

theorem comparator_ok (D : Data m n) (hf : ∀ i, 0 ≤ D.fee i) (hd : ∀ j i, 0 ≤ D.dist j i)
    (S : Finset (Fin m)) (a : Fin n → Fin m) (ha : ∀ j, a j ∈ S)
    (hcost : integralCost D.fee D.dist S a ≤ D.B) : Comparable D (intMove S a) := by
  refine ⟨fun j => ?_, fun i => ?_, fun j i => ?_⟩
  · simpa [arcs,intMove] using (pair_le D.fee D.dist hf hd S a ha j).trans hcost
  · by_cases hi : i ∈ S
    · simp only [intMove,hi,ite_true,le_refl,true_and]
      intro _
      have h1 := single_le_sum (fun i (_ : i ∈ S) => hf i) hi
      have h2 := sum_nonneg (s := univ) (fun j _ => hd j (a j))
      unfold integralCost at hcost; linarith
    · simp [intMove,hi]
  · by_cases h : a j = i
    · subst i; simp [intMove,bit,ha]
    · simp [intMove,bit,h]

/-- The baseline is always an alternative, so comparison covers expensive and zero optima. -/
def solve (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ j i, 0 ≤ d j i) (i₀ : Fin m) : Fraction m n :=
  let D := mkData f d hf hd i₀
  let z := integralFraction (univ.image D.base) D.base
  if 0 < D.B then
    let v := candidate D
    if fractionalCost f d v ≤ fractionalCost f d z then v else z
  else z

theorem solve_spec (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ j i, 0 ≤ d j i) (i₀ : Fin m) :
    let z := solve f d hf hd i₀
    Feasible z ∧ ∀ (S : Finset (Fin m)) (a : Fin n → Fin m), (∀ j, a j ∈ S) →
    fractionalCost f d z ≤ (1+1/(1000*((m:ℚ)+1)))*integralCost f d S a := by
  let D := mkData f d hf hd i₀
  let z := integralFraction (univ.image D.base) D.base
  let v := candidate D
  have hz : Feasible z := integral_feasible _ _ (fun j => mem_image_of_mem _ (mem_univ j))
  have hzB : fractionalCost f d z ≤ D.B := by
    rw [show z = integralFraction (univ.image D.base) D.base by rfl,integral_fraction_cost]
    exact baseline_cost f d hf _
  have hv : Feasible v := candidate_feasible D
  change Feasible (if 0 < D.B then (if fractionalCost f d v ≤ fractionalCost f d z then v else z) else z) ∧ _
  refine ⟨by split <;> first | assumption | split <;> assumption,?_⟩
  intro S a ha
  let O := integralCost f d S a
  let r : ℚ := 1+1/(1000*((m:ℚ)+1))
  have hO : 0 ≤ O := add_nonneg (sum_nonneg (fun i _ => hf i)) (sum_nonneg (fun j _ => hd j (a j)))
  have hOr : O ≤ r*O := by
    have hr : (1:ℚ) ≤ r := le_add_of_nonneg_right (by positivity)
    simpa using mul_le_mul_of_nonneg_right hr hO
  change fractionalCost f d (if 0 < D.B then (if fractionalCost f d v ≤ fractionalCost f d z then v else z) else z) ≤ r*O
  by_cases hB : 0 < D.B
  · rw [if_pos hB]
    by_cases hOB : O ≤ D.B
    · have ha' := comparator_ok D hf hd S a ha hOB
      have hh := compare_candidate D hf hd hB (intMove S a) ha'
      rw [int_move_cost] at hh
      have hvc : fractionalCost f d v ≤ r*O := hh hOB (budget_bound f d hf hd i₀ S a ha)
      split <;> rename_i h
      · exact hvc
      · exact (le_of_lt (lt_of_not_ge h)).trans hvc
    · have hzc := hzB.trans ((lt_of_not_ge hOB).le.trans hOr)
      split <;> rename_i h
      · exact h.trans hzc
      · exact hzc
  · rw [if_neg hB]; exact hzB.trans ((le_of_not_gt hB).trans (hO.trans hOr))

#print axioms solve_spec

/-- Raw feasible instance dimensions, including the empty facility and customer sets. -/
def fromRaw (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ j i, 0 ≤ d j i) : Fraction m n :=
  if hm : 0 < m then solve f d hf hd ⟨0,hm⟩ else ⟨fun _ _ => 0,fun _ => 0⟩

theorem fromRaw_spec (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ j i, 0 ≤ d j i) (h : 0 < n → 0 < m) :
    let z := fromRaw f d hf hd
    Feasible z ∧ ∀ (S : Finset (Fin m)) (a : Fin n → Fin m), (∀ j, a j ∈ S) →
    fractionalCost f d z ≤ (1+1/(1000*((m:ℚ)+1)))*integralCost f d S a := by
  by_cases hm : 0 < m
  · simpa [fromRaw,hm] using solve_spec f d hf hd ⟨0,hm⟩
  · have hn : n = 0 := by by_contra! hh; exact hm (h (by omega))
    have hm' : m = 0 := by omega
    subst n; subst m
    constructor
    · simp [fromRaw,Feasible]
    · intro S a _
      have hS : S = ∅ := Subsingleton.elim _ _
      simp [fromRaw,fractionalCost,integralCost,hS]

#print axioms fromRaw_spec
end UFL.Regret
