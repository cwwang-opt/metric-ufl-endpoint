import UFL.RunCounts

/-! Adaptive bit fixing with a physically stored vector at every iteration. -/
namespace UFL.ArrayChooser
open UFL.Controller UFL.RunCounts

def read (v : Vector ℚ N) : DeRand.Vector N := fun i ↦ v[i.val]

theorem read_set (v : Vector ℚ N) (i : Fin N) (a : ℚ) :
    read (v.set i.val a) = DeRand.setAt (read v) i a := by
  funext j
  by_cases h : i=j
  · subst j; simp [read,DeRand.setAt]
  · have hv : i.val ≠ j.val := fun c ↦ h (Fin.ext c)
    simp [read,DeRand.setAt,hv,Ne.symm h]

theorem read_ofFn (f : DeRand.Vector N) : read (Vector.ofFn f) = f := by
  funext i; simp [read]

/-- Each step calls the score at most twice and performs one array update.
    Temporary score arguments overlay a single coordinate on an array lookup. -/
def fixBits (G : DeRand.Vector N → ℚ) : List (Fin N) → Vector ℚ N → Vector ℚ N × ℕ
  | [], v => (v,0)
  | i :: is, v =>
    let b := DeRand.selectBool (read v i) (G (DeRand.setAt (read v) i 0))
      (G (DeRand.setAt (read v) i 1))
    let rest := fixBits G is (v.set i.val (DeRand.bitVal b))
    (rest.1,rest.2+2)

theorem fix_spec (G : DeRand.Vector N → ℚ) (is : List (Fin N)) (v : Vector ℚ N) :
    read (fixBits G is v).1 = DeRand.greedyBy G is (read v) ∧ (fixBits G is v).2=2*is.length := by
  induction is generalizing v with
  | nil => simp [fixBits,DeRand.greedyBy]
  | cons i is ih =>
    let b := DeRand.selectBool (read v i) (G (DeRand.setAt (read v) i 0)) (G (DeRand.setAt (read v) i 1))
    have h := ih (v.set i.val (DeRand.bitVal b))
    exact ⟨h.1.trans (congrArg (DeRand.greedyBy G is) (read_set _ _ _)),by
      change (fixBits G is (v.set i.val (DeRand.bitVal b))).2+2=2*(is.length+1)
      rw [h.2]; omega⟩

structure Selection (N : ℕ) where
  pivot : Option (Fin N)
  bits : Vector ℚ N
  calls : ℕ

def Selection.view (c : Selection N) := (c.pivot,read c.bits)

def chooseStored (p : Data N J) : Selection N :=
  let z := scan p none (List.finRange N)
  let bits := fixBits (p.source z.1).value (List.finRange N) (Vector.ofFn (p.remaining z.1))
  ⟨z.1,bits.1,z.2+bits.2⟩

theorem choose_spec (p : Data N J) :
    (chooseStored p).view=p.choose ∧ (chooseStored p).calls=(measuredChoice p).2 := by
  have h := fix_spec (p.source (scan p none (List.finRange N)).1).value (List.finRange N)
    (Vector.ofFn (p.remaining (scan p none (List.finRange N)).1))
  simp only [chooseStored,Selection.view,h.1,h.2,read_ofFn,measuredChoice,bit_scan_spec]
  rw [(scan_spec p (List.finRange N) none).1]
  exact ⟨rfl,True.intro⟩

theorem choose_bound (p : Data N J) : (chooseStored p).calls ≤ 4*N :=
  (choose_spec p).2.trans_le (choice_calls p).2

end UFL.ArrayChooser
