import UFL.PipelineMeter
import UFL.BoundaryLeaves
import UFL.PreparingMeter
import UFL.DenseAlgorithm

/-! Compose the measured fractional solver, the scale scan, and the materialized output.
The counter records the kinds of work specified by the component execution models. -/
namespace UFL.MeasuredEndpoint
open UFL.BoundaryMeter UFL.ExecPipeline UFL.DensePipeline UFL.DenseEndpoint
open UFL.RationalProblem
variable {m n : ℕ}

def discharge (p : Instance m n) (s : SetGreedy.State m) : Work (Output m n) :=
  let rows := Vector.ofFn (BoundaryLeaves.assign p.d s.sites s.nonempty)
  let a := rows.map Work.value
  have hrow (j : Fin n) : a.get j=ExecTerminal.assignment p.d s.sites s.nonempty j := by
    simpa only [a,rows,Vector.get_eq_getElem,Vector.getElem_map,Vector.getElem_ofFn] using
      (BoundaryLeaves.assign_profile p.d s.sites s.nonempty j).1
  let out : Output m n := ⟨s.sites,a,fun j => by rw [hrow]; exact (ExecTerminal.assigned p.d _ s.nonempty j).1⟩
  ⟨out,∑ j,(rows.get j).ticks⟩

private theorem equal_output (x y : Output m n) (hs : x.sites=y.sites)
    (ha : x.assignments=y.assignments) : x=y := by
  cases x; cases y
  simp_all only [Output.mk.injEq,and_self]

theorem discharge_spec (p : Instance m n) (s : SetGreedy.State m) :
    (discharge p s).value=pack (solution p s) ∧ (discharge p s).ticks ≤ n*(m*(2*m+2)) := by
  constructor
  · refine equal_output (discharge p s).value (pack (solution p s)) rfl ?_
    apply Vector.ext
    intro i hi
    simpa only [discharge,pack,solution,Vector.getElem_map,Vector.getElem_ofFn] using
      (BoundaryLeaves.assign_profile p.d s.sites s.nonempty ⟨i,hi⟩).1
  · have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
      (BoundaryLeaves.assign_profile p.d s.sites s.nonempty j).2)
    simpa only [discharge,Vector.get_eq_getElem,Vector.getElem_ofFn,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul] using h

def program (t : Table m n) (h : n=0 ∨ 0 < m) : Work (Output m n) :=
  if hn : n=0 then ⟨pack (emptySolution hn),0⟩ else
    let hm := h.resolve_left hn
    let p := t.problem
    let i : Fin m := ⟨0,hm⟩
    let l := Regret.measuredSolve p.fee p.d p.fee0 p.d0 i
    let v := EndToEnd.vector l.1
    let P := PreparingMeter.prepareWork p v (EndToEnd.feasible_vector (EndToEnd.input_spec p i).1) hm (Nat.pos_of_ne_zero hn)
    let r := PipelineMeter.scan p P.value hm
    let o := discharge p r.value
    ⟨o.value,l.2+P.ticks+r.ticks+o.ticks⟩

def bound (m n : ℕ) := Regret.workBudget m n+PreparingMeter.allowance m n
  (RunBudget.gridCap m (PrepParams.inverse m))+PipelineMeter.scanLimit m n+n*(m*(2*m+2))

private theorem allowance_mono (m n : ℕ) {d e : ℕ} (h : d ≤ e) :
    PreparingMeter.allowance m n d ≤ PreparingMeter.allowance m n e := by
  unfold PreparingMeter.allowance
  gcongr

theorem program_spec (t : Table m n) (h : n=0 ∨ 0 < m) :
    (program t h).value = pack (EndToEnd.algorithm t.problem h) ∧ (program t h).ticks ≤ bound m n := by
  by_cases hn : n=0
  · simp only [program,EndToEnd.algorithm,dif_pos hn,Nat.zero_le,and_self]
  · let hm := h.resolve_left hn
    let hp := Nat.pos_of_ne_zero hn
    let p := t.problem
    let i : Fin m := ⟨0,hm⟩
    let z := Regret.arraySolve p.fee p.d p.fee0 p.d0 i
    let v := EndToEnd.vector z
    let hv := EndToEnd.feasible_vector (EndToEnd.input_spec p i).1
    let P := PreparingMeter.prepareWork p v hv hm hp
    let s := PipelineMeter.scan p P.value hm
    obtain ⟨hp₁,hp₂⟩ := PreparingMeter.prepare_spec p v hv hm hp
    have hD : gridSize m ≤ RunBudget.gridCap m (PrepParams.inverse m) := Complexity.grid_polynomial ..
    have hp₃ := allowance_mono m n hD
    obtain ⟨he,hw⟩ := PipelineMeter.scan_spec p P.value hm
    obtain ⟨ho,hc⟩ := discharge_spec p s.value
    have hb := (Regret.measuredSolve_spec p.fee p.d p.fee0 p.d0 i).2
    simp only [program,EndToEnd.algorithm,dif_neg hn,ExecPipeline.solve]
    refine ⟨ho.trans (congrArg (fun x => pack (solution p x)) (he.trans ?_)),
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb (hp₂.trans hp₃)) hw) hc⟩
    exact congrArg (fun q => ExecPipeline.scan p q hm) hp₁

end UFL.MeasuredEndpoint
