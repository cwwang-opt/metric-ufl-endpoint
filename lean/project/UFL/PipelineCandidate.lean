import UFL.PipelineActive

namespace UFL.PipelineMeter
open Finset UFL.BoundaryMeter UFL.ExecPipeline UFL.RationalProblem
variable {m n : ℕ}

def initial (hm : 0 < m) (O : Finset (Fin m)) : SetGreedy.State m :=
  stateFrom O (singletonState hm)

def greedyLimit (m n : ℕ) :=
  let b := n*(2*m+2)
  (m+1)*(m*(m*(b+b))+b)

def augment (p : Instance m n) (hm : 0 < m) (O : Finset (Fin m)) :=
  BoundaryGreedy.run p.d p.fee (initial hm O) (BoundaryDistances.score p.d p.fee)
    (BoundaryDistances.score_eq p.d p.fee)

theorem augment_spec (p : Instance m n) (hm : 0 < m) (O : Finset (Fin m)) :
    (augment p hm O).follows (GreedyExec.run p.d p.fee (initial hm O)) (greedyLimit m n) :=
  BoundaryDistances.greedy_distance_reads p.d p.fee (initial hm O)

def oneLimit (m n : ℕ) :=
  3*RunBudget.scheduleWork m n (PrepParams.inverse m)+packLimit m n+greedyLimit m n

def staged (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (hm : 0 < m)
    (w : Fin m → ℚ) : Work (SetGreedy.State m) :=
  ((active p P w).bind (packing p P hm w)).bind (augment p hm)

theorem stages (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (hm : 0 < m)
    (w : Fin m → ℚ) : (staged p P hm w).follows
      (GreedyExec.run p.d p.fee (initial hm (ExecTerminal.opened w P (grid_pos hm) (runState p P w).active)))
      (oneLimit m n) :=
  Work.comp (Work.comp (active_spec p P w) (packing p P hm w) (ExecTerminal.opened w P (grid_pos hm))
    (packing_spec p P hm w)) (augment p hm) (fun O => GreedyExec.run p.d p.fee (initial hm O))
      (augment_spec p hm)

def one (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (hm : 0 < m) (k : ℕ) :=
  staged p P hm (fun i => ScaleGrid.factor (m+1) k*p.fee i)

theorem one_spec (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (hm : 0 < m) (k : ℕ) :
    (one p P hm k).value=candidate p P hm k ∧ (one p P hm k).ticks ≤ oneLimit m n := by
  let w := fun i => ScaleGrid.factor (m+1) k*p.fee i
  exact Work.retarget (stages p P hm w) (congrArg (GreedyExec.run p.d p.fee) (seed_view p P hm w).symm) rfl

end UFL.PipelineMeter
