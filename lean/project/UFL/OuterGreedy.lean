import UFL.OuterFormulas
import UFL.BoundaryGreedy

namespace UFL.OuterGreedy
open Finset UFL.OuterWord UFL.OuterFormulas UFL.BoundaryMeter UFL.BoundaryGreedy
open UFL.RationalProblem UFL.RatHeight

variable {m n b A : ℕ}

private theorem same_sites {s t : SetGreedy.State m} (e : s.sites=t.sites) : s=t := by
  cases s; cases t; cases e; rfl

def free (p : Instance m n) (fee : ∀ i,Form b A (p.fee i) 1) (s : SetGreedy.State m) (layout : ℕ) :
    Work (SetGreedy.State m) :=
  let f := keep (fun i ↦ test (fee i) (constant 0 (zero_b b))) (List.finRange m)
  ⟨⟨s.sites ∪ f.value.toFinset,s.nonempty.mono subset_union_left⟩,f.ticks+layout⟩

theorem free_spec (p : Instance m n) (fee : ∀ i,Form b A (p.fee i) 1) (s : SetGreedy.State m) (layout : ℕ) :
    (free p fee s layout).value=GreedyExec.free p.fee s ∧
    (free p fee s layout).ticks ≤ m*(budget b A 3+2)+layout := by
  constructor
  · apply same_sites
    ext i
    have h : p.fee i ≤ 0 ↔ p.fee i=0 := ⟨fun e ↦ le_antisymm e (p.fee0 i),fun e ↦ e.le⟩
    simp [free,GreedyExec.free,keep_mem,(test_spec _ _).1,h]
  · have h := keep_ticks (fun i ↦ test (fee i) (constant 0 (zero_b b))) (List.finRange m) _
      (fun i ↦ (test_spec (fee i) _).2)
    simpa only [free,List.length_finRange] using Nat.add_le_add_right h layout

def pairCost (m n b A layout : ℕ) := budget b A (scoreLen m n+scoreLen m n+1)+2+2*(n+1)*layout
def checkCost (m n b A layout : ℕ) := budget b A (scoreLen m n+1+1)+2+(n+1)*layout

def pair (p : Instance m n) (dist : ∀ j i,Form b A (p.d j i) 1)
    (fee : ∀ i,Form b A (p.fee i) 1) (s : SetGreedy.State m) (i j : Fin m) (layout : ℕ) : Work Bool :=
  let t := test (score p dist fee s i) (score p dist fee s j)
  ⟨t.value,t.ticks+2*(n+1)*layout⟩

def winners (p : Instance m n) (dist : ∀ j i,Form b A (p.d j i) 1)
    (fee : ∀ i,Form b A (p.fee i) 1) (s : SetGreedy.State m) (layout : ℕ) : Work (Finset (Fin m)) :=
  let t := keep (fun i ↦ checkAll (fun j ↦ pair p dist fee s j i layout) (List.finRange m)) (List.finRange m)
  ⟨t.value.toFinset,t.ticks+layout⟩

theorem winners_spec (p : Instance m n) (dist : ∀ j i,Form b A (p.d j i) 1)
    (fee : ∀ i,Form b A (p.fee i) 1) (s : SetGreedy.State m) (layout : ℕ) :
    (winners p dist fee s layout).value=GreedyExec.maximizers p.d p.fee s ∧
    (winners p dist fee s layout).ticks ≤ m*(m*pairCost m n b A layout)+layout := by
  constructor
  · ext i
    simp [winners,GreedyExec.maximizers,keep_mem,all_value,pair,(test_spec _ _).1]
  · have h i : (checkAll (fun j ↦ pair p dist fee s j i layout) (List.finRange m)).ticks ≤ m*pairCost m n b A layout := by
      simpa only [List.length_finRange] using all_ticks (fun j ↦ pair p dist fee s j i layout)
        (List.finRange m) (pairCost m n b A layout) (fun j ↦ Nat.add_le_add_right
          (test_spec (score p dist fee s j) (score p dist fee s i)).2 _)
    have ht := keep_ticks _ (List.finRange m) _ h
    simpa only [winners,List.length_finRange] using Nat.add_le_add_right ht layout

private theorem best_eq {U V : Finset (Fin m)} (h : U=V) (hu : U.Nonempty) (hv : V.Nonempty) :
    U.min' hu=V.min' hv := by subst V; rfl

def step (p : Instance m n) (dist : ∀ j i,Form b A (p.d j i) 1)
    (fee : ∀ i,Form b A (p.fee i) 1) (layout : ℕ) (s : SetGreedy.State m) : Work (SetGreedy.State m) :=
  let M := winners p dist fee s layout
  have hn : M.value.Nonempty := (winners_spec p dist fee s layout).1.symm ▸ GreedyExec.maximizers_nonempty p.d p.fee s
  let i := M.value.min' hn
  let check := test (score p dist fee s i) (constant 1 (one_b b))
  ⟨if check.value then s else ⟨insert i s.sites,insert_nonempty _ _⟩,
    M.ticks+(check.ticks+(n+1)*layout)+layout⟩

def stepLimit (m n b A layout : ℕ) := m*(m*pairCost m n b A layout)+layout+checkCost m n b A layout+layout

theorem step_spec (p : Instance m n) (dist : ∀ j i,Form b A (p.d j i) 1)
    (fee : ∀ i,Form b A (p.fee i) 1) (layout : ℕ) (s : SetGreedy.State m) :
    (step p dist fee layout s).value=GreedyExec.step p.d p.fee s ∧
    (step p dist fee layout s).ticks ≤ stepLimit m n b A layout := by
  let M := winners p dist fee s layout
  obtain ⟨he,hc⟩ := winners_spec p dist fee s layout
  have hn : M.value.Nonempty := he.symm ▸ GreedyExec.maximizers_nonempty p.d p.fee s
  let i := M.value.min' hn
  have eq : i=GreedyExec.best p.d p.fee s := best_eq he hn _
  let h := test_spec (score p dist fee s i) (constant 1 (one_b b))
  constructor
  · change (if (test (score p dist fee s i) (constant 1 (one_b b))).value then s else
        ⟨insert i s.sites,insert_nonempty _ _⟩)=_
    rw [h.1]
    by_cases hi : GreedyRat.score p.d p.fee s i ≤ 1
    · simpa [GreedyExec.step,←eq,hi,not_lt.mpr hi]
    · simpa [GreedyExec.step,←eq,hi,lt_of_not_ge hi]
  · exact Nat.add_le_add_right (Nat.add_le_add hc (Nat.add_le_add_right h.2 _)) layout

def run (p : Instance m n) (dist : ∀ j i,Form b A (p.d j i) 1)
    (fee : ∀ i,Form b A (p.fee i) 1) (layout : ℕ) (s : SetGreedy.State m) : Work (SetGreedy.State m) :=
  let f := free p fee s layout
  let t := iter (step p dist fee layout) f.value (m+1)
  ⟨t.value,f.ticks+t.ticks⟩

def runLimit (m n b A layout : ℕ) := m*(budget b A 3+2)+layout+(m+1)*stepLimit m n b A layout

theorem run_spec (p : Instance m n) (dist : ∀ j i,Form b A (p.d j i) 1)
    (fee : ∀ i,Form b A (p.fee i) 1) (layout : ℕ) (s : SetGreedy.State m) :
    (run p dist fee layout s).value=GreedyExec.run p.d p.fee s ∧
    (run p dist fee layout s).ticks ≤ runLimit m n b A layout := by
  let f := free p fee s layout
  obtain ⟨he,hc⟩ := free_spec p fee s layout
  have h := orbit_value p.d p.fee (step p dist fee layout) (fun x ↦ (step_spec p dist fee layout x).1) f.value (m+1)
  have e := congrArg (fun x ↦ GreedyExec.orbit p.d p.fee x (m+1)) he
  exact ⟨h.trans e,Nat.add_le_add hc (iter_budget _ _ _ _ (fun x ↦ (step_spec p dist fee layout x).2))⟩

end UFL.OuterGreedy
