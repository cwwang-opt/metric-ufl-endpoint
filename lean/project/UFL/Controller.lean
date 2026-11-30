import UFL.RowMoments
import Mathlib

/-! Executable rational controller for a *concrete* one-pivot UFL state.
Every candidate carries its pivot identity through minimum-score selection.
Here the finite active slots are numbered with Fin N; a slot's fee is the
fee of its original facility. -/
namespace UFL.Controller
open UFL.DeRand

structure Data (N J : ℕ) where
  g : ℚ
  s : ℚ
  fee : Fin N → ℚ
  d : Fin J → Fin N → ℚ
  cap : Fin J → ℚ
  track : Fin J → Finset (Fin N)
  retain : Fin J → ℚ
  intercept : ℚ
  slope : ℚ
  tail : Fin J → ℚ
  q : Fin N → Fin N → ℚ

namespace Data
variable {N J : ℕ} (p : Data N J)

def keep (z : Option (Fin N)) (j : Fin J) (i : Fin N) : Bool :=
  decide (i ∈ p.track j) && match z with
  | none => true
  | some h => decide (h ∉ p.track j ∨ p.retain j*p.d j i < p.d j h)

def newCap (z : Option (Fin N)) (j : Fin J) : ℚ :=
  match z with
  | none => p.cap j
  | some h => min (p.cap j) (p.d j h)

def eligible (z : Option (Fin N)) (j : Fin J) : List (Fin N) :=
  (List.finRange N).filter (p.keep z j)

def sites (z : Option (Fin N)) (j : Fin J) : List (SiteCoeff N) :=
  (p.eligible z j).map (fun i => ⟨i,p.g,p.g*p.d j i⟩)

def rows (z : Option (Fin N)) : List (AlignedRow N) :=
  (List.finRange J).map (fun j => ⟨p.intercept,p.slope,p.newCap z j,p.tail j,p.sites z j⟩)

def probability (z : Option (Fin N)) : ℚ :=
  match z with
  | none => 1 - N*(p.s*p.g)
  | some _ => p.s*p.g

def remaining (z : Option (Fin N)) (i : Fin N) : ℚ :=
  match z with
  | none => 1
  | some h => 1-p.q h i

def baseFee (z : Option (Fin N)) : ℚ := z.elim 0 p.fee

def fees : List (Weight N) := (List.finRange N).map (fun i => (i,p.g*p.fee i))

theorem distinct (z : Option (Fin N)) (r : AlignedRow N) (hr : r ∈ p.rows z) :
    (r.sites.map SiteCoeff.site).Nodup := by
  obtain ⟨j,_,h⟩ := List.mem_map.mp hr
  subst r
  simpa [sites,eligible,List.map_map,Function.comp_def] using (List.nodup_finRange N).filter (p.keep z j)

def source (z : Option (Fin N)) : InputSource N :=
  ⟨p.probability z,p.remaining z,p.baseFee z,p.fees,p.rows z,p.distinct z⟩

def score (z : Option (Fin N)) : ℚ := (p.source z).value (p.remaining z)

def improve (best challenger : Option (Fin N)) : Option (Fin N) :=
  if p.probability challenger > 0 ∧
      (p.probability best ≤ 0 ∨ p.score challenger < p.score best) then challenger else best

def pivot : Option (Fin N) := (List.finRange N).foldl (fun best i => p.improve best (some i)) none

def choose : Option (Fin N) × DeRand.Vector N :=
  let z := p.pivot
  (z,greedyBy (p.source z).value (List.finRange N) (p.remaining z))

def trackedAfter (j : Fin J) : Finset (Fin N) :=
  (p.track j).filter (fun i => p.keep p.choose.1 j i = true ∧ p.choose.2 i = 1)

theorem retain_equiv (z : Option (Fin N)) (j : Fin J) (i : Fin N) :
    p.keep z j i = true ↔ i ∈ p.track j ∧
      (∀ h, z=some h → h ∈ p.track j → p.retain j*p.d j i < p.d j h) := by
  cases z with
  | none => simp [keep]
  | some h => simp [keep, or_iff_not_imp_left]

end Data
end UFL.Controller
