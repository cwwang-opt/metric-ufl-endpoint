import UFL.BoundaryDistances
import UFL.ExecPipeline

/-! Scalar input-table reads charged to all objective evaluations of the final scan. -/

namespace UFL.BoundaryObjective
open Finset UFL.BoundaryMeter UFL.BoundaryDistances UFL.RationalProblem
open scoped BigOperators
variable {m n : ℕ}

def readCost (p : Instance m n) (s : SetGreedy.State m) : Work ℚ :=
  let opening := sumRows (call p.fee) (s.sites.sort (· ≤ ·))
  let connection := sumRows (near p.d s) (List.finRange n)
  ⟨opening.value+connection.value,opening.ticks+connection.ticks⟩

theorem value_eq (p : Instance m n) (s : SetGreedy.State m) :
    (readCost p s).value=ExecPipeline.stateCost p s := by
  let xs := s.sites.sort (· ≤ ·)
  have setEq : xs.toFinset=s.sites := by ext i; simp [xs]
  have hs := List.sum_toFinset p.fee (Finset.sort_nodup s.sites (· ≤ ·))
  change (∑ i∈xs.toFinset,p.fee i)=(xs.map p.fee).sum at hs
  rw [setEq] at hs
  simp only [readCost,sum_value,call,near_eq,ExecPipeline.stateCost,Fin.sum_univ_def]
  exact congrArg (· + _) hs.symm

theorem read_budget (p : Instance m n) (s : SetGreedy.State m) : (readCost p s).ticks ≤ m+n*(2*m+1) := by
  have hc : s.sites.card ≤ m := by simpa using s.sites.card_le_univ
  have hopen := sum_ticks (call p.fee) (s.sites.sort (· ≤ ·)) 1 (fun _ ↦ le_refl _)
  simp only [Finset.length_sort,Nat.mul_one] at hopen
  have hconn := sum_ticks (near p.d s) (List.finRange n) (2*m+1) (fun j ↦ by rw [near_ticks]; omega)
  simp only [List.length_finRange] at hconn
  exact Nat.add_le_add (hopen.trans hc) hconn

def scan {A : Type*} (cost : A → Work ℚ) (first : A) : List A → Work A
  | [] => ⟨first,0⟩
  | x::xs => let a := cost x
             let b := cost first
             let rest := scan cost (if a.value<b.value then x else first) xs
             ⟨rest.value,a.ticks+b.ticks+rest.ticks⟩

theorem scan_eq {A : Type*} (cost : A → Work ℚ) (xs : List A) (first : A) :
    (scan cost first xs).value=ScaleGrid.scan (fun a ↦ (cost a).value) first xs := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem scan_ticks {A : Type*} (cost : A → Work ℚ) (xs : List A) (first : A) (b : ℕ)
    (hb : ∀ x,(cost x).ticks ≤ b) : (scan cost first xs).ticks ≤ xs.length*(b+b) := by
  induction xs generalizing first with
  | nil => simp [scan]
  | cons x xs ih =>
    let best := if (cost x).value<(cost first).value then x else first
    have h1 := hb x
    have h2 := hb first
    have ht := ih best
    simp only [scan,List.length_cons,Nat.succ_mul]
    change _+_+(scan cost best xs).ticks ≤ _
    omega

theorem scalar_reads (p : Instance m n) (xs : List (SetGreedy.State m)) (s : SetGreedy.State m) :
    let t := scan (readCost p) s xs
    let b := m+n*(2*m+1)
    t.value=ScaleGrid.scan (ExecPipeline.stateCost p) s xs ∧ t.ticks ≤ xs.length*(b+b) := by
  refine ⟨?_,scan_ticks (readCost p) xs s _ (read_budget p)⟩
  simp only [scan_eq,value_eq]

end UFL.BoundaryObjective
