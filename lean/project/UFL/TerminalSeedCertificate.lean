import UFL.ExecPhysical

/-! Turn a physical terminal certificate into a weak scalar seed at an abstract state. -/

open Finset
open scoped BigOperators

namespace UFL.TerminalSeedCertificate
open UFL.LPInterface UFL.ExecPipeline
variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X]

def Valid (q : Input m n X) (w : Fin m → ℚ) (b : SetGreedy.State m) : Prop :=
  SetGreedy.openedCost (fun i ↦ (w i:ℝ)) b + (∑ j,SetGreedy.near (fun j i ↦ (q.d j i:ℝ)) b j) ≤
    (1+(1/1000)/((m+1:ℕ):ℝ))*((∑ i,w i*q.y i:ℚ):ℝ) +
    ((1+2/Real.exp 1)+(1/1000)/((m+1:ℕ):ℝ))*(connLP q:ℝ)

private theorem retain (phi : SetGreedy.State m → Prop) (O : Finset (Fin m))
    (fallback : SetGreedy.State m) (hO : O.Nonempty) (h : phi ⟨O,hO⟩) : phi (stateFrom O fallback) :=
  Eq.mpr (congrArg phi (stateFrom_eq O fallback hO)) h

attribute [local irreducible] stateFrom ExecTerminal.opened SetGreedy.openedCost SetGreedy.near

theorem weak (q : Input m n X) (D : ℕ) (u : ℚ) (P : Prepare.Data D u q.y q.x q.d)
    (w : Fin m → ℚ) (hw : ∀ i,0 ≤ w i) (hD : 0 < D) (hn : 0 < n)
    (hu : 0 ≤ (u:ℝ)) (hsmall : (u:ℝ) ≤ 1/10) (heta : 10*(u:ℝ)=(1/1000)/((m+1:ℕ):ℝ))
    (t : RunState.State (Fin m) (Fin n) D) (fallback : SetGreedy.State m)
    (hinv : RunState.Inv q.loc q.cli (fun j ↦ (P.R j:ℝ)) P.S (1/(D:ℝ)) t)
    (cap : ∃ x : ℝ,
      RunCost.energy t (fun i ↦ (w i:ℝ)) q.loc q.cli x (1/(D:ℝ)) (fun j ↦ 5*(P.R j:ℝ)) ≤
      (∑ i ∈ P.A,(1/(D:ℝ))*(w i.1:ℝ)) + (1+2/Real.exp 1+(u:ℝ)/8)*
        (∑ j,∑ i ∈ P.S j,(1/(D:ℝ))*dist (q.cli j) (q.loc i.1))) :
    Valid q w (stateFrom (ExecTerminal.opened w P hD t.active) fallback) := by
  obtain ⟨x,hcap⟩ := cap
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have unit : (1/(D:ℝ))*(D:ℝ)=1 := by field_simp [hd.ne']
  obtain ⟨hO,hout⟩ := ExecTerminal.priced_finish q hn w hw P hD t (1/(D:ℝ)) x
    (one_div_nonneg.mpr hd.le) unit hinv
  let O := ExecTerminal.opened w P hD t.active
  have hs : Valid q w ⟨O,hO⟩ :=
    weak_of_seed_cost q w hw D u P hu hsmall heta O hO (ExecTerminal.assignment q.d O hO)
      (fun j ↦ (ExecTerminal.assigned q.d O hO j).1) (hout.trans hcap)
  exact retain (Valid q w) O fallback hO hs

end UFL.TerminalSeedCertificate
