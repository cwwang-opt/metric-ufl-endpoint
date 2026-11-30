import UFL.BinaryEndpoint
import UFL.BinaryInput

/-! The combined, charged calculation can be invoked from a list of ordinary
    bits without supplying a fractional solution, a certificate, or the dimensions. -/
namespace UFL.BinaryStreamEndpoint
open UFL.DensePipeline UFL.DenseEndpoint UFL.TableDecode UFL.TableStream UFL.WordStore

structure Answer where
  solution : StreamSolver.Answer
  bodyWork : ℕ

def onData (x : Decoded) : Option Answer :=
  if h : StreamSolver.Valid x then
    if ready : x.n=0 ∨ 0 < x.m then
      let t := StreamSolver.asTable x h
      let r := BinaryEndpoint.run t ready
      some ⟨⟨x.m,x.n,r.value⟩,r.front+r.rounding⟩
    else none
  else none

def onTape (s : Tape) : Option Answer :=
  let header := cut s
  if BinaryWords.val header.field ≤ s.length ∧ BinaryWords.val (cut header.rest).field ≤ s.length then
    onData (decode s)
  else none

def run (bits : List Bool) : Option Answer := (BinaryInput.scan bits).tape.bind onTape

theorem invoked (t : Table m n) (h : n=0 ∨ 0 < m) :
    let r := BinaryEndpoint.run t h
    run (BinaryInput.encode (tape t))=some ⟨⟨m,n,r.value⟩,r.front+r.rounding⟩ := by
  have size := (comparable t).1
  obtain ⟨hm,hn,_,_⟩ := DenseSize.covers t h
  have ok : BinaryWords.val (cut (tape t)).field ≤ (tape t).length ∧
      BinaryWords.val (cut (cut (tape t)).rest).field ≤ (tape t).length := by
    simpa only [tape,cut_prepend,dim_correct] using And.intro (hm.trans size) (hn.trans size)
  have valid : StreamSolver.Valid (data t) := ⟨t.fees_nonneg,t.dist_nonneg,t.triangle⟩
  have ready : (data t).n=0 ∨ 0 < (data t).m := h
  change run _=_
  rw [run,BinaryInput.read]
  change onTape (tape t)=_
  rw [onTape,if_pos ok,TableDecode.original,onData,dif_pos valid,dif_pos ready]
  rfl

/-- The body work here is precisely the comparator, grid preparation and
    rounding/augmentation/assignment counter. Input loading has its own decoder. -/
theorem endpoint : ∃ C k : ℕ, ∀ {m n : ℕ} (t : Table m n) (h : n=0 ∨ 0 < m),
    let bits := BinaryInput.encode (tape t)
    ∃ (out : Output m n) (work : ℕ),run bits=some ⟨⟨m,n,out⟩,work⟩ ∧
      work ≤ C*(bits.length+1)^k ∧
      (ExecPipeline.objective t.problem out.view:ℝ) ≤ EndpointConstant.rho*(OptimalEndpoint.optimum t h:ℝ) := by
  obtain ⟨C,k,checked⟩ := BinaryEndpoint.endpoint
  refine ⟨C,k,?_⟩
  intro m n t h
  let r := BinaryEndpoint.run t h
  obtain ⟨_,hc,hs⟩ := checked t h
  obtain ⟨O,a,ha,he⟩ := OptimalEndpoint.attained t h
  have le : DenseSize.size t ≤ (BinaryInput.encode (tape t)).length := by
    rw [BinaryInput.length]
    have h' := (comparable t).1
    omega
  refine ⟨r.value,r.front+r.rounding,invoked t h,hc.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right le 1) k)),?_⟩
  exact he ▸ hs O a ha

#print axioms endpoint
end UFL.BinaryStreamEndpoint
