import UFL.RunCache

namespace CacheSmoke
open Finset UFL.RationalRun UFL.RunCache

def same (a b : State m J Δ) : Bool :=
  decide (a.active=b.active) && (List.finRange J).all
    (fun j ↦ decide (a.tracked j=b.tracked j ∧ a.cap j=b.cap j))

def check (d : Fin 2 → Fin 2 → ℚ) (fee : Fin 2 → ℚ) (s : ℚ) (r : ℕ) : Bool :=
  let A := (univ : Finset (Slot 2 1))
  let S := fun j : Fin 2 ↦ A.filter (fun i ↦ i.1=j)
  let R := fun _ : Fin 2 ↦ (2:ℚ)
  let t := start A S R
  same (runCached d fee R 1 s 3 3 t r) (run d fee R 1 s 3 3 t r)

def sample : List Bool := do
  let sameSite ← [false,true]
  let s ← [0,1/3,1/2]
  let r ← [0,1,2,3]
  let d := fun j i ↦ if sameSite || i=j then (0:ℚ) else 2
  pure (check d (fun i ↦ if i=0 then 0 else 7/5) s r)

#guard sample.length=24
#guard sample.all id
#eval (sample.length,sample.all id)
end CacheSmoke
