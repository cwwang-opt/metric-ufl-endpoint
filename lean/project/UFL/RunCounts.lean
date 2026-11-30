import UFL.RationalRun
import UFL.StepCounts
import UFL.RatHeight

/-! Counts and state invariants for the physical `RationalRun` controller. -/

namespace UFL.RunCounts

open Finset UFL.DeRand UFL.Controller UFL.RationalRun UFL.ScoreBits UFL.RatHeight

def contest (p : Data N J) (a b : Option (Fin N)) : Option (Fin N) × ℕ :=
  if 0 < p.probability b then
    if p.probability a ≤ 0 then (b,0)
    else (if p.score b < p.score a then b else a,2)
  else (a,0)

theorem contest_spec (p : Data N J) (a b : Option (Fin N)) :
    (contest p a b).1=p.improve a b ∧ (contest p a b).2 ≤ 2 := by
  by_cases h : 0 < p.probability b <;> by_cases h' : p.probability a ≤ 0 <;>
    simp [contest,Data.improve,h,h']

def scan (p : Data N J) (a : Option (Fin N)) : List (Fin N) → Option (Fin N) × ℕ
  | [] => (a,0)
  | h :: hs => let cmp := contest p a (some h); let rest := scan p cmp.1 hs; (rest.1,cmp.2+rest.2)

theorem scan_spec (p : Data N J) (hs : List (Fin N)) (a : Option (Fin N)) :
    (scan p a hs).1=hs.foldl (fun x i ↦ p.improve x (some i)) a ∧
      (scan p a hs).2 ≤ 2*hs.length := by
  induction hs generalizing a with
  | nil => simp [scan]
  | cons i hs ih =>
    have hc := contest_spec p a (some i)
    have h := ih (contest p a (some i)).1
    constructor
    · change (scan p (contest p a (some i)).1 hs).1 = _
      rw [h.1,hc.1]; rfl
    · change (contest p a (some i)).2 + (scan p (contest p a (some i)).1 hs).2 ≤ 2*(hs.length+1)
      omega

def bitScan (G : Vector N → ℚ) : List (Fin N) → Vector N → Vector N × ℕ
  | [], v => (v,0)
  | k :: ks, v =>
    let b := selectBool (v k) (G (setAt v k 0)) (G (setAt v k 1))
    let rest := bitScan G ks (setAt v k (bitVal b))
    (rest.1,rest.2+2)

theorem bit_scan_spec (G : Vector N → ℚ) (ks : List (Fin N)) (v : Vector N) :
    bitScan G ks v = (greedyBy G ks v,2*ks.length) := by
  induction ks generalizing v with
  | nil => rfl
  | cons i ks ih => simp [bitScan,greedyBy,ih,Nat.mul_add]

def measuredChoice (p : Data N J) : (Option (Fin N) × Vector N) × ℕ :=
  let pw := scan p none (List.finRange N)
  let bw := bitScan (p.source pw.1).value (List.finRange N) (p.remaining pw.1)
  ((pw.1,bw.1),pw.2+bw.2)

theorem choice_calls (p : Data N J) : (measuredChoice p).1=p.choose ∧ (measuredChoice p).2 ≤ 4*N := by
  have hp := scan_spec p (List.finRange N) none
  simp only [measuredChoice,bit_scan_spec,Data.choose,Data.pivot,hp.1,List.length_finRange,true_and]
  simp only [List.length_finRange] at hp
  omega

theorem sites_length (p : Data N J) (z : Option (Fin N)) (j : Fin J) : (p.sites z j).length ≤ N := by
  simpa [Data.sites,Data.eligible] using List.length_filter_le (p.keep z j) (List.finRange N)

theorem score_measure (p : Data N J) (z : Option (Fin N)) (v : Vector N) :
    let c := UFL.StepCounts.stage (p.baseFee z) p.fees (p.rows z) v
    c.value = (p.source z).value v ∧ c.ops ≤ UFL.StepCounts.scoreCost N J N := by
  have h := UFL.StepCounts.stage_spec (p.baseFee z) p.fees (p.rows z) v N (by
    intro r hr; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr; exact sites_length p z j)
  simpa [Data.fees,Data.rows,Data.source,InputSource.value] using h

theorem active_cap (t : State m J Δ) : t.active.card ≤ m*Δ := by
  simpa [Slot] using Finset.card_le_univ t.active

theorem tracked_cap (t : State m J Δ) (j : Fin J) : (t.tracked j).card ≤ m*Δ := by
  simpa [Slot] using Finset.card_le_univ (t.tracked j)

theorem active_score_calls (t : State m J Δ) (p : Data t.active.card J) :
    (measuredChoice p).2 ≤ 4*(m*Δ) :=
  Nat.le_trans (choice_calls p).2 (Nat.mul_le_mul_left 4 (active_cap t))

/-- Instrument the actual loop with its data-dependent number of score queries.
    The selected value agrees with the original deterministic controller. -/
def measuredRun (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n T : ℕ) (init : State m J Δ) : ℕ → State m J Δ × ℕ
  | 0 => (init,0)
  | r+1 => let prev := measuredRun d w R g s n T init r
           let p := data prev.1 d w R g s n r T
           (advance prev.1 p,prev.2+(measuredChoice p).2)

theorem run_score_calls (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n T : ℕ) (init : State m J Δ) (r : ℕ) :
    (measuredRun d w R g s n T init r).1 = run d w R g s n T init r ∧
    (measuredRun d w R g s n T init r).2 ≤ r*(4*(m*Δ)) := by
  induction r with
  | zero => simp [measuredRun,run]
  | succ r ih =>
    let prev := (measuredRun d w R g s n T init r).1
    have h := active_score_calls prev (data prev d w R g s n r T)
    constructor
    · change advance prev (data prev d w R g s n r T) = _
      dsimp only [prev]; rw [ih.1]; rfl
    · change (measuredRun d w R g s n T init r).2 +
        (measuredChoice (data prev d w R g s n r T)).2 ≤ (r+1)*(4*(m*Δ))
      rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_le_add ih.2 h

/-- A persistent coordinate map can have at most one indirection per fixed bit.
    The comparison count is for real index lookups, with short circuit at a hit. -/
def overlay (p : Vector N) : List (Fin N × ℚ) → Fin N → ℚ × ℕ
  | [], i => (p i,1)
  | (k,q) :: xs, i => if k=i then (q,1) else let t := overlay p xs i; (t.1,t.2+1)

theorem overlay_spec (p : Vector N) (xs : List (Fin N × ℚ)) (i : Fin N) :
    (overlay p xs i).1=(xs.foldr (fun el v ↦ setAt v el.1 el.2) p) i ∧
      (overlay p xs i).2 ≤ xs.length+1 := by
  induction xs with
  | nil => simp [overlay]
  | cons a xs ih =>
    rcases a with ⟨k,q⟩
    by_cases h : k=i
    · subst k; simp [overlay,setAt]
    · simp [overlay,h,setAt,Ne.symm h,ih.1]; omega

theorem table_cells {K : ℕ} {V : Type*} (f : Fin K → V) :
    (Array.ofFn f).size = K ∧ ∀ i : Fin K, table f i=f i := ⟨by simp,table_apply f⟩

end UFL.RunCounts
