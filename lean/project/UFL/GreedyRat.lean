import UFL.SetGreedy

/-! Exact rational evaluation of every order comparison in the finite-set augmentation. -/
open Finset
open scoped BigOperators

namespace UFL.GreedyRat

variable {m n : ℕ}

def near (d : Fin n → Fin m → ℚ) (s : SetGreedy.State m) (j : Fin n) : ℚ :=
  s.sites.inf' s.nonempty (d j)

def score (d : Fin n → Fin m → ℚ) (fee : Fin m → ℚ) (s : SetGreedy.State m)
    (i : Fin m) : ℚ := (∑ j, max (near d s j - d j i) 0)/fee i

theorem near_eq (d : Fin n → Fin m → ℚ) (s : SetGreedy.State m) (j : Fin n) :
    SetGreedy.near (fun j i ↦ (d j i : ℝ)) s j = (near d s j : ℝ) := by
  obtain ⟨i,hi,hmin⟩ := s.sites.exists_min_image (d j) s.nonempty
  have qr : near d s j = d j i :=
    le_antisymm (Finset.inf'_le (d j) hi) (Finset.le_inf' _ _ (fun b hb ↦ hmin b hb))
  rw [qr]
  apply le_antisymm (Finset.inf'_le (fun b ↦ (d j b:ℝ)) hi)
  apply Finset.le_inf' s.nonempty _
  intro b hb
  exact_mod_cast hmin b hb

theorem score_eq (d : Fin n → Fin m → ℚ) (fee : Fin m → ℚ) (s : SetGreedy.State m)
    (i : Fin m) :
    SetGreedy.ratio (fun j i ↦ (d j i:ℝ)) (fun i ↦ (fee i:ℝ)) s i = (score d fee s i:ℝ) := by
  simp only [SetGreedy.ratio,SetGreedy.gain,near_eq,score]
  push_cast
  rfl

theorem comparison (d : Fin n → Fin m → ℚ) (fee : Fin m → ℚ) (s : SetGreedy.State m)
    (i k : Fin m) :
    SetGreedy.ratio (fun j i ↦ (d j i:ℝ)) (fun i ↦ (fee i:ℝ)) s i ≤
      SetGreedy.ratio (fun j i ↦ (d j i:ℝ)) (fun i ↦ (fee i:ℝ)) s k ↔
    score d fee s i ≤ score d fee s k := by
  rw [score_eq,score_eq]
  exact_mod_cast Iff.rfl

theorem improving (d : Fin n → Fin m → ℚ) (fee : Fin m → ℚ) (s : SetGreedy.State m)
    (i : Fin m) :
    1 < SetGreedy.ratio (fun j i ↦ (d j i:ℝ)) (fun i ↦ (fee i:ℝ)) s i ↔
    1 < score d fee s i := by
  rw [score_eq]
  exact_mod_cast Iff.rfl

end UFL.GreedyRat
