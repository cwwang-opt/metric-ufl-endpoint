import UFL.TableDecode
import UFL.OptimalEndpoint

/-! Raw self-delimited tape entry point. Both dimensions are checked against
    the physical input length before any dimension-sized vector is created. -/
namespace UFL.StreamSolver
open UFL.TableDecode UFL.TableStream UFL.WordStore UFL.DensePipeline UFL.DenseEndpoint

def Valid (x : Decoded) : Prop :=
  (∀ i,0 ≤ x.fees.get i) ∧ (∀ j i,0 ≤ (x.distances.get j).get i) ∧
  (∀ j k i h,(x.distances.get j).get i ≤ 
    (x.distances.get j).get h+(x.distances.get k).get h+(x.distances.get k).get i)

instance (x : Decoded) : Decidable (Valid x) := by unfold Valid; infer_instance

def asTable (x : Decoded) (hv : Valid x) : Table x.m x.n :=
  ⟨x.fees,x.distances,hv.1,hv.2.1,hv.2.2⟩

abbrev Answer := (m : ℕ) × (n : ℕ) × Output m n

def runData (raw : Decoded) : Option Answer :=
  if h : Valid raw then
    (DenseEndpoint.solve (asTable raw h)).map (fun out ↦ ⟨raw.m,raw.n,out⟩)
  else none

def run (s : Tape) : Option Answer :=
  let head := cut s
  let cols := BinaryWords.val head.field
  let rows := BinaryWords.val (cut head.rest).field
  if cols ≤ s.length ∧ rows ≤ s.length then runData (decode s) else none

theorem from_table (t : Table m n) (h : n=0 ∨ 0 < m) :
    run (tape t)=(DenseEndpoint.solve t).map (fun out ↦ (⟨m,n,out⟩ : Answer)) := by
  obtain ⟨hm,hn,_,_⟩ := DenseSize.covers t h
  have size := (comparable t).1
  have valid : Valid (data t) := ⟨t.fees_nonneg,t.dist_nonneg,t.triangle⟩
  have head : BinaryWords.val (cut (tape t)).field=m := by simp only [tape,cut_prepend,dim_correct]
  have next : BinaryWords.val (cut (cut (tape t)).rest).field=n := by simp only [tape,cut_prepend,dim_correct]
  have ok : BinaryWords.val (cut (tape t)).field ≤ (tape t).length ∧
      BinaryWords.val (cut (cut (tape t)).rest).field ≤ (tape t).length := by
    rw [head,next]
    exact ⟨hm.trans size,hn.trans size⟩
  rw [run,if_pos ok,TableDecode.original,runData,dif_pos valid]
  rfl

theorem endpoint (t : Table m n) (h : n=0 ∨ 0 < m) :
    ∃ out : Output m n,run (tape t)=some ⟨m,n,out⟩ ∧
      (ExecPipeline.objective t.problem out.view:ℝ) ≤ EndpointConstant.rho*(OptimalEndpoint.optimum t h:ℝ) := by
  obtain ⟨out,he,hc⟩ := OptimalEndpoint.endpoint t h
  exact ⟨out,by rw [from_table t h,he]; rfl,hc⟩

#print axioms endpoint
end UFL.StreamSolver
