import UFL.ExecPrepCache
import UFL.ExecTerminal
import UFL.GreedyExec
import UFL.RationalProblem
import UFL.RunCache
import UFL.NumericSchedule
import UFL.ScaleGrid

/-! An executable rational facility/assignment algorithm for a supplied feasible LP vector. -/

open Finset
open scoped BigOperators

namespace UFL.ExecPipeline
open UFL.RationalProblem UFL.LPMatrix

variable {m n : ℕ}

abbrev gridSize (m : ℕ) := Complexity.grid m (PrepParams.inverse m)
abbrev eps (m : ℕ) : ℚ := 1/(PrepParams.inverse m:ℚ)
abbrev Prepared (p : Instance m n) (v : Var m n → ℚ) :=
  Prepare.Data (gridSize m) (eps m) (fun i ↦ v (.inl i)) (fun j i ↦ v (.inr (j,i))) p.d

theorem grid_pos (hm : 0 < m) : 0<gridSize m := (PrepParams.parameters m hm).1

def prepare (p : Instance m n) (v : Var m n → ℚ) (hv : feasible v) (hm : 0 < m) (hn : 0 < n) :
    Prepared p v := by
  obtain ⟨hD,hu0,hu,htau,hbudget,hgrid,_,_⟩ := PrepParams.parameters m hm
  apply ExecPrepCache.cached
  exact ExecPrepare.build hn (gridSize m) (eps m) (eps m/m) (fun i ↦ v (.inl i))
    (fun j i ↦ v (.inr (j,i))) p.d hD hu0 hu htau hbudget hgrid (fun i ↦ hv.1 _) hv.2.1
    (fun j i ↦ hv.1 _) hv.2.2.1 p.d0 hv.2.2.2

def runState (p : Instance m n) {v : Var m n → ℚ} (P : Prepared p v) (w : Fin m → ℚ) :=
  let U := PrepParams.inverse m
  let T := Complexity.rounds m U
  let g : ℚ := 1/(gridSize m:ℚ)
  let s : ℚ := 1/(Complexity.stepDen m U:ℚ)
  RunCache.runCached p.d w P.R g s (NumericSchedule.degree U T) T (RationalRun.start P.A P.S P.R) T

theorem runState_eq (p : Instance m n) {v : Var m n → ℚ} (P : Prepared p v) (w : Fin m → ℚ) :
    runState p P w =
      let U := PrepParams.inverse m
      let T := Complexity.rounds m U
      let g : ℚ := 1/(gridSize m:ℚ)
      let s : ℚ := 1/(Complexity.stepDen m U:ℚ)
      RationalRun.run p.d w P.R g s (NumericSchedule.degree U T) T (RationalRun.start P.A P.S P.R) T :=
  RunCache.run_cached_eq ..

def singletonState (hm : 0 < m) : SetGreedy.State m :=
  ⟨{⟨0,hm⟩},singleton_nonempty _⟩

/-- Keep the nonemptiness decision behind a small function with a concrete set argument. -/
@[noinline] def stateFrom (O : Finset (Fin m)) (fallback : SetGreedy.State m) : SetGreedy.State m :=
  if hO : O.Nonempty then ⟨O,hO⟩ else fallback

theorem stateFrom_eq (O : Finset (Fin m)) (fallback : SetGreedy.State m) (hO : O.Nonempty) :
    stateFrom O fallback=⟨O,hO⟩ := by simp only [stateFrom,dif_pos hO]

def seed (p : Instance m n) {v : Var m n → ℚ} (P : Prepared p v) (hm : 0 < m) (w : Fin m → ℚ) :
    SetGreedy.State m :=
  let t := runState p P w
  let O := ExecTerminal.opened w P (grid_pos hm) t.active
  stateFrom O (singletonState hm)

theorem seed_view (p : Instance m n) {v : Var m n → ℚ} (P : Prepared p v) (hm : 0 < m) (w : Fin m → ℚ) :
    seed p P hm w=stateFrom (ExecTerminal.opened w P (grid_pos hm) (runState p P w).active)
      (singletonState hm) := rfl

def candidate (p : Instance m n) {v : Var m n → ℚ} (P : Prepared p v) (hm : 0 < m) (k : ℕ) :=
  let δ := ScaleGrid.factor (m+1) k
  GreedyExec.run p.d p.fee (seed p P hm (fun i ↦ δ*p.fee i))

def stateCost (p : Instance m n) (s : SetGreedy.State m) : ℚ :=
  (∑ i ∈ s.sites,p.fee i) + ∑ j,GreedyRat.near p.d s j

def scan (p : Instance m n) {v : Var m n → ℚ} (P : Prepared p v) (hm : 0 < m) : SetGreedy.State m :=
  let indices := (ScaleGrid.candidates (m+1)).sort (· ≤ ·)
  ScaleGrid.scan (stateCost p) (singletonState hm) (indices.map (candidate p P hm))

theorem scan_le (p : Instance m n) {v : Var m n → ℚ} (P : Prepared p v) (hm : 0 < m)
    (k : ℕ) (hk : k ∈ ScaleGrid.candidates (m+1)) :
    stateCost p (scan p P hm) ≤ stateCost p (candidate p P hm k) := by
  apply (ScaleGrid.scan_min (stateCost p) _ (singletonState hm)).2
  exact List.mem_map.mpr ⟨k,by simpa using hk,rfl⟩

structure Solution (m n : ℕ) where
  sites : Finset (Fin m)
  assign : Fin n → Fin m
  served : ∀ j,assign j ∈ sites

def objective (p : Instance m n) (s : Solution m n) : ℚ :=
  (∑ i ∈ s.sites,p.fee i) + ∑ j,p.d j (s.assign j)

def solution (p : Instance m n) (s : SetGreedy.State m) : Solution m n :=
  ⟨s.sites,ExecTerminal.assignment p.d s.sites s.nonempty,
    fun j ↦ (ExecTerminal.assigned p.d s.sites s.nonempty j).1⟩

theorem cost_eq (p : Instance m n) (s : SetGreedy.State m) : objective p (solution p s)=stateCost p s := by
  apply congrArg ((∑ i ∈ s.sites,p.fee i) + ·)
  apply sum_congr rfl
  intro j _
  have h := ExecTerminal.assigned p.d s.sites s.nonempty j
  exact le_antisymm (le_inf' s.nonempty _ h.2) (inf'_le (p.d j) h.1)

theorem positive_facilities (v : Var m n → ℚ) (hv : feasible v) (hn : 0 < n) : 0 < m := by
  by_contra he
  have hz : m=0 := by omega
  subst m
  have bad := hv.2.2.2 ⟨0,hn⟩
  simp at bad

def emptySolution (h : n=0) : Solution m n :=
  ⟨∅,fun j ↦ Fin.elim0 (Fin.cast h j),fun j ↦ Fin.elim0 (Fin.cast h j)⟩

def solve (p : Instance m n) (v : Var m n → ℚ) (hv : feasible v) : Solution m n :=
  if h : n=0 then emptySolution h else
    let hn := Nat.pos_of_ne_zero h
    let hm := positive_facilities v hv hn
    let P := prepare p v hv hm hn
    solution p (scan p P hm)

end UFL.ExecPipeline
