import UFL.BoundaryRanks
import UFL.BoundaryGreedy

/-! Count individual distance-table reads in a complete augmentation with verified output. -/

namespace UFL.BoundaryDistances
open Finset UFL.BoundaryMeter
open scoped BigOperators

variable {m n : ℕ}

def near (d : Fin n → Fin m → ℚ) (s : SetGreedy.State m) (j : Fin n) : Work ℚ :=
  let a := BoundaryRanks.choose (d j) Fin.val Fin.val_injective s.sites s.nonempty
  let z := call (d j) a.value
  ⟨z.value,a.ticks+z.ticks⟩

theorem near_eq (d : Fin n → Fin m → ℚ) (s : SetGreedy.State m) (j : Fin n) :
    (near d s j).value=GreedyRat.near d s j := by
  simp only [near,call,BoundaryRanks.choose_eq]
  have h := ExecSelect.argmin_spec (d j) Fin.val Fin.val_injective s.sites s.nonempty
  exact le_antisymm (le_inf' s.nonempty _ h.2) (inf'_le _ h.1)

theorem near_ticks (d : Fin n → Fin m → ℚ) (s : SetGreedy.State m) (j : Fin n) :
    (near d s j).ticks=2*s.sites.card+1 := by simp only [near,call,BoundaryRanks.choose_ticks]

def sumRows {I : Type*} (f : I → Work ℚ) : List I → Work ℚ
  | [] => ⟨0,0⟩
  | x::xs => let a := f x
             let tail := sumRows f xs
             ⟨a.value+tail.value,a.ticks+tail.ticks⟩

theorem sum_value {I : Type*} (f : I → Work ℚ) (xs : List I) :
    (sumRows f xs).value=(xs.map (fun x ↦ (f x).value)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumRows,List.map_cons,List.sum_cons,ih]

theorem sum_ticks {I : Type*} (f : I → Work ℚ) (xs : List I) (b : ℕ) (hb : ∀ x,(f x).ticks ≤ b) :
    (sumRows f xs).ticks ≤ xs.length*b := by
  induction xs with
  | nil => simp [sumRows]
  | cons x xs ih =>
    have hx := hb x
    simp only [sumRows,List.length_cons,Nat.succ_mul]
    omega

def gain (d : Fin n → Fin m → ℚ) (s : SetGreedy.State m) (i : Fin m) (j : Fin n) : Work ℚ :=
  let old := near d s j
  let new := call (d j) i
  ⟨max (old.value-new.value) 0,old.ticks+new.ticks⟩

def score (d : Fin n → Fin m → ℚ) (w : Fin m → ℚ) (s : SetGreedy.State m) (i : Fin m) : Work ℚ :=
  let a := sumRows (gain d s i) (List.finRange n)
  ⟨a.value/w i,a.ticks⟩

theorem score_eq (d : Fin n → Fin m → ℚ) (w : Fin m → ℚ) (s : SetGreedy.State m) (i : Fin m) :
    (score d w s i).value=GreedyRat.score d w s i := by
  simp only [score,sum_value,gain,call,near_eq,GreedyRat.score,Fin.sum_univ_def]

theorem score_ticks (d : Fin n → Fin m → ℚ) (w : Fin m → ℚ) (s : SetGreedy.State m) (i : Fin m) :
    (score d w s i).ticks ≤ n*(2*m+2) := by
  have h j : (gain d s i j).ticks ≤ 2*m+2 := by
    have hc : s.sites.card ≤ m := by simpa using s.sites.card_le_univ
    simp only [gain,near_ticks,call]
    omega
  simpa only [score,List.length_finRange] using sum_ticks (gain d s i) (List.finRange n) _ h

theorem greedy_distance_reads (d : Fin n → Fin m → ℚ) (w : Fin m → ℚ) (s : SetGreedy.State m) :
    let work := BoundaryGreedy.run d w s (score d w) (score_eq d w)
    let b := n*(2*m+2)
    work.value=GreedyExec.run d w s ∧ work.ticks ≤ (m+1)*(m*(m*(b+b))+b) :=
  ⟨BoundaryGreedy.run_eq ..,BoundaryGreedy.run_ticks d w s _ _ _ (score_ticks d w)⟩

#print axioms UFL.BoundaryDistances.greedy_distance_reads

end UFL.BoundaryDistances
