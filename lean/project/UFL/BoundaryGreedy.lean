import UFL.BoundaryMeter

/-! Reproduce the maximizer tests, original-index tie break and improvement test. The
    counter can charge either a score query or the cost of computing that score. -/

namespace UFL.BoundaryGreedy
open Finset UFL.BoundaryMeter

def checkAll {I : Type*} (p : I → Work Bool) : List I → Work Bool
  | [] => ⟨true,0⟩
  | a::xs => let x := p a
             if x.value then let r := checkAll p xs; ⟨r.value,x.ticks+r.ticks⟩
             else ⟨false,x.ticks⟩

theorem all_value {I : Type*} (p : I → Work Bool) (xs : List I) :
    (checkAll p xs).value=true ↔ ∀ i∈xs,(p i).value=true := by
  induction xs with
  | nil => simp [checkAll]
  | cons a xs ih => cases h : (p a).value <;> simp [checkAll,h,ih]

theorem all_ticks {I : Type*} (p : I → Work Bool) (xs : List I) (b : ℕ) (hb : ∀ i,(p i).ticks ≤ b) :
    (checkAll p xs).ticks ≤ xs.length*b := by
  induction xs with
  | nil => simp [checkAll]
  | cons a xs ih =>
    have ha := hb a
    cases h : (p a).value <;> simp only [checkAll,h,Bool.false_eq_true,↓reduceIte,List.length_cons,Nat.succ_mul]
    all_goals omega

def keep {I : Type*} (p : I → Work Bool) : List I → Work (List I)
  | [] => ⟨[],0⟩
  | x::xs => let here := p x
             let tail := keep p xs
             ⟨if here.value then x::tail.value else tail.value,here.ticks+tail.ticks⟩

theorem keep_mem {I : Type*} (p : I → Work Bool) (xs : List I) (i : I) :
    i∈(keep p xs).value ↔ i∈xs ∧ (p i).value=true := by
  induction xs with
  | nil => simp [keep]
  | cons a xs ih =>
    cases h : (p a).value <;> simp only [keep,h,Bool.false_eq_true,↓reduceIte,List.mem_cons,ih]
    all_goals aesop

theorem keep_ticks {I : Type*} (p : I → Work Bool) (xs : List I) (b : ℕ) (hb : ∀ i,(p i).ticks ≤ b) :
    (keep p xs).ticks ≤ xs.length*b := by
  induction xs with
  | nil => simp [keep]
  | cons a xs ih =>
    simp only [keep,List.length_cons,Nat.succ_mul]
    have ha := hb a
    omega

variable {m n : ℕ}

def geProbe (scores : Fin m → Work ℚ) (i j : Fin m) : Work Bool :=
  let other := scores j
  let here := scores i
  ⟨decide (other.value ≤ here.value),other.ticks+here.ticks⟩

def maximal (scores : Fin m → Work ℚ) (i : Fin m) : Work Bool :=
  checkAll (geProbe scores i) (List.finRange m)

theorem maximal_spec (scores : Fin m → Work ℚ) (i : Fin m) : (maximal scores i).value=true ↔
    ∀ j,(scores j).value ≤ (scores i).value := by simp [maximal,all_value,geProbe]

def maxSet (scores : Fin m → Work ℚ) : Work (Finset (Fin m)) :=
  let xs := keep (maximal scores) (List.finRange m)
  ⟨xs.value.toFinset,xs.ticks⟩

theorem max_eq (d : Fin n → Fin m → ℚ) (w : Fin m → ℚ) (s : SetGreedy.State m)
    (sc : Fin m → Work ℚ) (he : ∀ i,(sc i).value=GreedyRat.score d w s i) :
    (maxSet sc).value=GreedyExec.maximizers d w s := by
  ext i
  simp [maxSet,keep_mem,maximal_spec,he,GreedyExec.maximizers]

theorem max_ticks (sc : Fin m → Work ℚ) (b : ℕ) (hc : ∀ i,(sc i).ticks ≤ b) :
    (maxSet sc).ticks ≤ m*(m*(b+b)) := by
  have h (i : Fin m) : (maximal sc i).ticks ≤ m*(b+b) := by
    simpa only [maximal,List.length_finRange] using all_ticks (geProbe sc i) (List.finRange m) (b+b)
      (fun j ↦ Nat.add_le_add (hc j) (hc i))
  simpa only [maxSet,List.length_finRange] using keep_ticks (maximal sc) (List.finRange m) _ h

def step (d : Fin n → Fin m → ℚ) (w : Fin m → ℚ) (s : SetGreedy.State m)
    (sc : Fin m → Work ℚ) (he : ∀ i,(sc i).value=GreedyRat.score d w s i) : Work (SetGreedy.State m) :=
  let sites := maxSet sc
  have hn : sites.value.Nonempty := (max_eq d w s sc he).symm ▸ GreedyExec.maximizers_nonempty d w s
  let i := sites.value.min' hn
  let chosen := sc i
  let result : SetGreedy.State m := if 1<chosen.value then ⟨insert i s.sites,insert_nonempty _ _⟩ else s
  ⟨result,sites.ticks+chosen.ticks⟩

private theorem min_congr {A B : Finset (Fin m)} (e : A=B) (ha : A.Nonempty) (hb : B.Nonempty) :
    A.min' ha=B.min' hb := by subst B; rfl

theorem step_eq (d : Fin n → Fin m → ℚ) (w : Fin m → ℚ) (s : SetGreedy.State m)
    (sc : Fin m → Work ℚ) (he : ∀ i,(sc i).value=GreedyRat.score d w s i) :
    (step d w s sc he).value=GreedyExec.step d w s := by
  let M := (maxSet sc).value
  have hm : M=GreedyExec.maximizers d w s := max_eq d w s sc he
  have hn : M.Nonempty := hm.symm ▸ GreedyExec.maximizers_nonempty d w s
  let i := M.min' hn
  let z := GreedyExec.best d w s
  have ei : i=z := min_congr hm hn (GreedyExec.maximizers_nonempty d w s)
  have evalue : (sc i).value=GreedyRat.score d w s z := (he i).trans (congrArg (GreedyRat.score d w s) ei)
  let addSite := fun k ↦ (⟨insert k s.sites,insert_nonempty k s.sites⟩ : SetGreedy.State m)
  change (if 1<(sc i).value then addSite i else s) =
    (if 1<GreedyRat.score d w s z then addSite z else s)
  rw [← evalue]
  by_cases h : 1<(sc i).value
  · simpa only [if_pos h] using congrArg addSite ei
  · simp only [if_neg h]

theorem step_ticks (d : Fin n → Fin m → ℚ) (w : Fin m → ℚ) (s : SetGreedy.State m)
    (sc : Fin m → Work ℚ) (he : ∀ i,(sc i).value=GreedyRat.score d w s i)
    (b : ℕ) (hc : ∀ i,(sc i).ticks ≤ b) : (step d w s sc he).ticks ≤ m*(m*(b+b))+b :=
  Nat.add_le_add (max_ticks sc b hc) (hc _)

def run (d : Fin n → Fin m → ℚ) (w : Fin m → ℚ) (s : SetGreedy.State m)
    (sc : SetGreedy.State m → Fin m → Work ℚ) (he : ∀ a i,(sc a i).value=GreedyRat.score d w a i) :=
  iter (fun a ↦ step d w a (sc a) (he a)) (GreedyExec.free w s) (m+1)

theorem run_eq (d : Fin n → Fin m → ℚ) (w : Fin m → ℚ) (s : SetGreedy.State m)
    (sc : SetGreedy.State m → Fin m → Work ℚ) (he : ∀ a i,(sc a i).value=GreedyRat.score d w a i) :
    (run d w s sc he).value=GreedyExec.run d w s :=
  orbit_value d w _ (fun a ↦ step_eq d w a _ _) _ _

theorem run_ticks (d : Fin n → Fin m → ℚ) (w : Fin m → ℚ) (s : SetGreedy.State m)
    (sc : SetGreedy.State m → Fin m → Work ℚ) (he : ∀ a i,(sc a i).value=GreedyRat.score d w a i)
    (b : ℕ) (hc : ∀ a i,(sc a i).ticks ≤ b) :
    (run d w s sc he).ticks ≤ (m+1)*(m*(m*(b+b))+b) :=
  iter_budget _ _ _ _ (fun a ↦ step_ticks d w a _ _ b (hc a))

theorem score_probe_bound (d : Fin n → Fin m → ℚ) (w : Fin m → ℚ) (s : SetGreedy.State m) :
    let comp := run d w s (fun a ↦ call (GreedyRat.score d w a)) (fun _ _ ↦ rfl)
    comp.value=GreedyExec.run d w s ∧ comp.ticks ≤ (m+1)*(m*(m*2)+1) :=
  ⟨run_eq ..,run_ticks d w s _ _ 1 (fun _ _ ↦ le_refl _)⟩

end UFL.BoundaryGreedy
