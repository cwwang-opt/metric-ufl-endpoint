import UFL.PipelineCandidate

namespace UFL.PipelineMeter
open Finset UFL.BoundaryMeter UFL.ExecPipeline UFL.RationalProblem
variable {m n : ℕ}

theorem map_bound {A B : Type*} (f : A → Work B) (xs : List A) (b : ℕ)
    (h : ∀ x,(f x).ticks ≤ b) : (BoundaryMeter.map f xs).ticks ≤ xs.length*b := by
  induction xs with
  | nil => simp [BoundaryMeter.map]
  | cons x xs ih => simpa only [BoundaryMeter.map,List.length_cons,Nat.succ_mul,Nat.add_comm] using
      Nat.add_le_add (h x) ih

def scan (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (hm : 0 < m) :
    Work (SetGreedy.State m) :=
  let indices := (ScaleGrid.candidates (m+1)).sort (· ≤ ·)
  let candidates := BoundaryMeter.map (one p P hm) indices
  let best := BoundaryObjective.scan (BoundaryObjective.readCost p) (singletonState hm) candidates.value
  ⟨best.value,candidates.ticks+best.ticks⟩

def scanLimit (m n : ℕ) :=
  let b := m+n*(2*m+1)
  (2000*(m+1)+1)*(oneLimit m n+(b+b))

theorem scan_spec (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (hm : 0 < m) :
    (scan p P hm).value=ExecPipeline.scan p P hm ∧ (scan p P hm).ticks ≤ scanLimit m n := by
  let xs := (ScaleGrid.candidates (m+1)).sort (· ≤ ·)
  let c := BoundaryMeter.map (one p P hm) xs
  have cv : c.value=xs.map (candidate p P hm) := by
    exact (BoundaryMeter.map_value (one p P hm) xs).trans
      (congrArg xs.map (funext (fun k => (one_spec p P hm k).1)))
  have hl : xs.length=2000*(m+1)+1 := by simp only [xs,Finset.length_sort,ScaleGrid.candidate_count]
  have hlen : c.value.length=xs.length := by rw [cv,List.length_map]
  obtain ⟨he,hb⟩ := BoundaryObjective.scalar_reads p c.value (singletonState hm)
  refine ⟨he.trans (congrArg (ScaleGrid.scan (stateCost p) (singletonState hm)) cv),?_⟩
  have hh := map_bound (one p P hm) xs (oneLimit m n) (fun k => (one_spec p P hm k).2)
  rw [hlen,hl] at hb
  rw [hl] at hh
  let b := m+n*(2*m+1)
  change c.ticks+(BoundaryObjective.scan (BoundaryObjective.readCost p) (singletonState hm) c.value).ticks ≤
    (2000*(m+1)+1)*(oneLimit m n+(b+b))
  rw [Nat.mul_add (2000*(m+1)+1) (oneLimit m n) (b+b)]
  exact Nat.add_le_add hh hb

end UFL.PipelineMeter
