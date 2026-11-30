import UFL.ControllerFields
import UFL.TapeReads

namespace UFL.ControllerTape
open UFL.ControllerFields UFL.Controller UFL.WordStore UFL.RationalStorage

def read (p : Data N J) (u : ℕ) (keys : List (Key N J)) :=
  runBinary ((keys.map (address N J)).map CachedReadTrace.address)
    (wire (List.ofFn (word p u)))

def unit (M u : ℕ) :=
  let W := 2*(u+1)+1
  M*(3*M+3)+1+(4*(M*(W+1))+2*W+1)

/-- Every requested numerical or set-membership field is read through its
    physical binary address from the same flat tape. -/
theorem read_many (p : Data N J) (u : ℕ) (hp : RunHeights.Bounded p u) (keys : List (Key N J)) :
    let x := read p u keys
    x.answers.map (decodeField (u+1)) =
      keys.map (fun k ↦ ((field p k).num,(field p k).den)) ∧
    x.finalTape=wire (List.ofFn (word p u)) ∧ x.ticks ≤ keys.length*unit (slots N J) u := by
  let ids := keys.map (address N J)
  obtain ⟨answers,tape,work⟩ := CachedReadTrace.reads ids (word p u) (2*(u+1)+1) (fun i ↦ (word_size p u i).le)
  refine ⟨?_,tape,by simpa only [read,unit,ids,List.length_map] using work⟩
  change ((runBinary _ _).answers).map _=_
  rw [answers]
  simp only [ids,List.map_map,Function.comp_def,ControllerFields.correct p u hp]

#print axioms read_many
end UFL.ControllerTape
