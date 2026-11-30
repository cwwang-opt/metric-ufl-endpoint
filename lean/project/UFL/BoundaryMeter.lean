import UFL.ExecSelect
import UFL.GreedyExec
import UFL.ScaleGrid

/-! A traced finite primitive call carries its output and one additive resource counter. -/

namespace UFL.BoundaryMeter
open Finset

structure Work (A : Type*) where
  value : A
  ticks : ℕ
  deriving Repr

def call {A B : Type*} (f : A → B) (x : A) : Work B := ⟨f x,1⟩

def map {A B : Type*} (f : A → Work B) : List A → Work (List B)
  | [] => ⟨[],0⟩
  | x::xs =>
      let a := f x
      let b := map f xs
      ⟨a.value::b.value,a.ticks+b.ticks⟩

theorem map_value {A B : Type*} (f : A → Work B) (xs : List A) :
    (map f xs).value = xs.map (fun x ↦ (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [map,List.map_cons,ih]

theorem map_calls {A B : Type*} (f : A → B) (xs : List A) :
    (map (call f) xs).ticks = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [map,call,List.length_cons] at ih ⊢; omega

def scan {A : Type*} (cost : A → ℚ) (first : A) : List A → Work A
  | [] => ⟨first,0⟩
  | x::xs =>
      let next := call cost x
      let old := call cost first
      let best := if next.value < old.value then x else first
      let rest := scan cost best xs
      ⟨rest.value,next.ticks+old.ticks+rest.ticks⟩

theorem scan_value {A : Type*} (cost : A → ℚ) (xs : List A) (first : A) :
    (scan cost first xs).value = ScaleGrid.scan cost first xs := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem scan_cost_calls {A : Type*} (cost : A → ℚ) (xs : List A) (first : A) :
    (scan cost first xs).ticks = 2*xs.length := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih => simp only [scan,call,ih,List.length_cons]; omega

/-- Reproduce the actual prefixRun recurrence. Each successful iteration calls `select` once. -/
def prefixRun {A : Type*} [DecidableEq A] (select : (B : Finset A) → B.Nonempty → Work A) :
    ℕ → Finset A → Work (Finset A)
  | 0,_ => ⟨∅,0⟩
  | k+1,B => if h : B.Nonempty then
      let a := select B h
      let rest := prefixRun select k (B.erase a.value)
      ⟨insert a.value rest.value,a.ticks+rest.ticks⟩
    else ⟨∅,0⟩

theorem prefix_value {A : Type*} [DecidableEq A] (cost : A → ℚ) (index : A → ℕ)
    (hi : Function.Injective index) (select : (B : Finset A) → B.Nonempty → Work A)
    (same : ∀ B h,(select B h).value=ExecSelect.argmin cost index hi B h) (k : ℕ) (B : Finset A) :
    (prefixRun select k B).value = ExecSelect.firstK cost index hi k B := by
  induction k generalizing B with
  | zero => rfl
  | succ k ih => by_cases h : B.Nonempty <;> simp only [prefixRun,ExecSelect.firstK,h,↓reduceDIte,same,ih]

theorem prefix_budget {A : Type*} [DecidableEq A] (select : (B : Finset A) → B.Nonempty → Work A)
    (k budget : ℕ) (B : Finset A) (bound : ∀ S ⊆ B,∀ h,(select S h).ticks ≤ budget) :
    (prefixRun select k B).ticks ≤ k*budget := by
  induction k generalizing B with
  | zero => simp [prefixRun]
  | succ k ih =>
    by_cases h : B.Nonempty
    · simp only [prefixRun,h,↓reduceDIte,Nat.succ_mul]
      have hs := bound B (subset_refl _) h
      have ht := ih (B.erase (select B h).value) (fun S hS hh ↦ bound S (hS.trans (erase_subset _ _)) hh)
      omega
    · simp [prefixRun,h]

/-- Count the actual sequential iterations of the executable augmentation. -/
def iter {A : Type*} (step : A → Work A) (first : A) : ℕ → Work A
  | 0 => ⟨first,0⟩
  | k+1 => let prev := iter step first k
           let next := step prev.value
           ⟨next.value,prev.ticks+next.ticks⟩

theorem orbit_value {m n : ℕ} (d : Fin n → Fin m → ℚ) (w : Fin m → ℚ)
    (step : SetGreedy.State m → Work (SetGreedy.State m))
    (same : ∀ x,(step x).value=GreedyExec.step d w x) (s : SetGreedy.State m) (k : ℕ) :
    (iter step s k).value=GreedyExec.orbit d w s k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iter,GreedyExec.orbit,same,ih]

theorem iter_budget {A : Type*} (step : A → Work A) (s : A) (k budget : ℕ)
    (bound : ∀ x,(step x).ticks ≤ budget) : (iter step s k).ticks ≤ k*budget := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    simp only [iter,Nat.succ_mul]
    exact Nat.add_le_add ih (bound _)

theorem orbit_calls {m n : ℕ} (d : Fin n → Fin m → ℚ) (w : Fin m → ℚ)
    (s : SetGreedy.State m) (k : ℕ) : (iter (call (GreedyExec.step d w)) s k).ticks=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iter,call,Nat.succ_eq_add_one] at ih ⊢; omega

end UFL.BoundaryMeter
