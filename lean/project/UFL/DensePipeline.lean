import UFL.ExecPipelineProof
import UFL.DenseInput

/-! Array-backed entry point for the binary explicit-table input convention. -/

namespace UFL.DensePipeline
open UFL.LPMatrix

def solve {m n : ℕ} (t : Table m n) (a : Vector ℚ (nv m n))
    (h : feasible (readLP (m:=m) (n:=n) a)) : ExecPipeline.Solution m n :=
  ExecPipeline.solve t.problem (readLP (m:=m) (n:=n) a) h

theorem cost_bound {m n : ℕ} (t : Table m n) (a : Vector ℚ (nv m n))
    (h : feasible (readLP (m:=m) (n:=n) a)) :
    (ExecPipeline.objective t.problem (solve t a h):ℝ) ≤
      (EndpointConstant.rho-(1/200)/((m+1:ℕ):ℝ))*(ExecPipeline.fractionalCost t.problem (readLP a):ℝ) :=
  ExecPipeline.solve_bound t.problem (readLP a) h

/-- A caller can pass just arrays. Finite rational comparisons check all input promises. -/
def solve? {m n : ℕ} (r : Raw m n) : Option (ExecPipeline.Solution m n) :=
  if h : Valid r then some (solve (r.table h) r.fractional h.2.2.2) else none

theorem checked_solve {m n : ℕ} (r : Raw m n) (h : Valid r) :
    solve? r = some (solve (r.table h) r.fractional h.2.2.2) := by simp [solve?,h]

theorem checked_cost {m n : ℕ} (r : Raw m n) (h : Valid r) :
    ∃ s, solve? r=some s ∧ (ExecPipeline.objective (r.table h).problem s:ℝ) ≤
      (EndpointConstant.rho-(1/200)/((m+1:ℕ):ℝ))*
        (ExecPipeline.fractionalCost (r.table h).problem (readLP r.fractional):ℝ) :=
  ⟨_,checked_solve r h,cost_bound (r.table h) r.fractional h.2.2.2⟩

#print axioms UFL.DensePipeline.cost_bound
#print axioms UFL.DensePipeline.checked_cost

#guard (solve? (⟨Vector.replicate 1 0,Vector.replicate 0 (Vector.replicate 1 0),
  Vector.replicate (nv 1 0) 0⟩ : Raw 1 0)).map (fun s ↦ s.sites.card) == some 0
#guard (solve? (⟨Vector.replicate 1 0,Vector.replicate 1 (Vector.replicate 1 0),
  Vector.replicate (nv 1 1) 0⟩ : Raw 1 1)).isNone

end UFL.DensePipeline
