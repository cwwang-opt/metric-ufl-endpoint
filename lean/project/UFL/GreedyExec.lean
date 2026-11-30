import UFL.GreedyRat

/-! Executable rational augmentation with the original least-site tie rule. -/

open Finset
open scoped BigOperators

namespace UFL.GreedyExec

variable {m n : ℕ} (d : Fin n → Fin m → ℚ) (fee : Fin m → ℚ)

def maximizers (s : SetGreedy.State m) : Finset (Fin m) :=
  univ.filter (fun i ↦ ∀ b, GreedyRat.score d fee s b ≤ GreedyRat.score d fee s i)

theorem maximizers_nonempty (s : SetGreedy.State m) : (maximizers d fee s).Nonempty := by
  have ne : (univ : Finset (Fin m)).Nonempty := s.nonempty.mono (subset_univ _)
  obtain ⟨i,hi,h⟩ := univ.exists_max_image (GreedyRat.score d fee s) ne
  exact ⟨i,mem_filter.mpr ⟨hi,fun b ↦ h b (mem_univ _)⟩⟩

def best (s : SetGreedy.State m) : Fin m :=
  (maximizers d fee s).min' (maximizers_nonempty d fee s)

theorem best_eq (s : SetGreedy.State m) : best d fee s =
    SetGreedy.best (fun j i ↦ (d j i:ℝ)) (fun i ↦ (fee i:ℝ)) s := by
  let D := fun j i ↦ (d j i:ℝ)
  let W := fun i ↦ (fee i:ℝ)
  have hi := min'_mem _ (maximizers_nonempty d fee s)
  have hmax (b : Fin m) : GreedyRat.score d fee s b ≤ GreedyRat.score d fee s (best d fee s) :=
    (mem_filter.mp hi).2 b
  apply le_antisymm
  · apply min'_le
    exact mem_filter.mpr ⟨mem_univ _,fun b ↦ (GreedyRat.comparison d fee s b _).mp
      (SetGreedy.best_ge D W s b)⟩
  · unfold SetGreedy.best
    apply min'_le
    exact mem_filter.mpr ⟨mem_univ _,fun b ↦ (GreedyRat.comparison d fee s b _).mpr (hmax b)⟩

def free (s : SetGreedy.State m) : SetGreedy.State m :=
  ⟨s.sites ∪ univ.filter (fun i ↦ fee i=0),s.nonempty.mono subset_union_left⟩

private theorem ext_sites {a b : SetGreedy.State m} (h : a.sites=b.sites) : a=b := by
  cases a; cases b; cases h; rfl

theorem free_eq (s : SetGreedy.State m) : free fee s =
    SetGreedy.addFree (fun i ↦ (fee i:ℝ)) s := by
  apply ext_sites
  ext i
  simp [free,SetGreedy.addFree]

def step (s : SetGreedy.State m) : SetGreedy.State m :=
  let i := best d fee s
  if 1 < GreedyRat.score d fee s i then ⟨insert i s.sites,insert_nonempty _ _⟩ else s

theorem step_eq (s : SetGreedy.State m) : step d fee s =
    SetGreedy.advance (fun j i ↦ (d j i:ℝ)) (fun i ↦ (fee i:ℝ)) s := by
  let D := fun j i ↦ (d j i:ℝ)
  let W := fun i ↦ (fee i:ℝ)
  have hp : 1 < SetGreedy.ratio D W s (SetGreedy.best D W s) ↔
      1 < GreedyRat.score d fee s (best d fee s) := by
    rw [← best_eq d fee s]
    exact GreedyRat.improving d fee s _
  dsimp only [D,W] at hp
  apply ext_sites
  by_cases h : 1 < GreedyRat.score d fee s (best d fee s)
  · simp only [step,SetGreedy.advance,if_pos h,if_pos (hp.mpr h)]
    rw [best_eq d fee s]
  · simp only [step,SetGreedy.advance,if_neg h,if_neg (fun hr ↦ h (hp.mp hr))]

def orbit (seed : SetGreedy.State m) : ℕ → SetGreedy.State m
  | 0 => seed
  | k+1 => step d fee (orbit seed k)

theorem orbit_eq (seed : SetGreedy.State m) (k : ℕ) : orbit d fee seed k =
    SetGreedy.orbit (fun j i ↦ (d j i:ℝ)) (fun i ↦ (fee i:ℝ)) seed k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [orbit,SetGreedy.orbit,ih,step_eq]

def run (seed : SetGreedy.State m) : SetGreedy.State m := orbit d fee (free fee seed) (m+1)

theorem run_eq (seed : SetGreedy.State m) : run d fee seed =
    SetGreedy.orbit (fun j i ↦ (d j i:ℝ)) (fun i ↦ (fee i:ℝ))
      (SetGreedy.addFree (fun i ↦ (fee i:ℝ)) seed) (m+1) := by
  rw [run,orbit_eq,free_eq]

end UFL.GreedyExec
