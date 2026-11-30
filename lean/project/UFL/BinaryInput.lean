import UFL.StreamSolver

/-! Two ordinary bits represent each tape symbol. The decoder rejects an odd
    trailing bit and the unused symbol. The cost counts consumed input bits,
    emitted tape cells, and the end-of-input test. -/
namespace UFL.BinaryInput
open UFL.WordStore UFL.TableStream UFL.DensePipeline UFL.DenseEndpoint

def encode : Tape → List Bool
  | [] => []
  | .bit b::s => false::b::encode s
  | .stop::s => true::false::encode s

structure Scan where
  tape : Option Tape
  work : ℕ
  deriving DecidableEq

def scan : List Bool → Scan
  | [] => ⟨some [],1⟩
  | [_] => ⟨none,2⟩
  | true::true::_ => ⟨none,2⟩
  | true::false::xs =>
    let r := scan xs
    ⟨r.tape.map (Cell.stop::·),3+r.work⟩
  | false::b::xs =>
    let r := scan xs
    ⟨r.tape.map (Cell.bit b::·),3+r.work⟩

theorem read (s : Tape) : scan (encode s)=⟨some s,3*s.length+1⟩ := by
  induction s with
  | nil => rfl
  | cons c xs ih =>
    cases c <;> simp only [encode,scan,ih,Option.map_some,List.length_cons,Scan.mk.injEq,true_and] <;> omega

theorem length (s : Tape) : (encode s).length=2*s.length := by
  induction s with
  | nil => rfl
  | cons c xs ih => cases c <;> simp only [encode,List.length_cons,ih] <;> omega

def run (bits : List Bool) : Option StreamSolver.Answer := (scan bits).tape.bind StreamSolver.run

theorem endpoint (t : Table m n) (h : n=0 ∨ 0 < m) :
    let input := encode (tape t)
    2*DenseSize.size t ≤ input.length ∧ input.length ≤ 12*DenseSize.size t ∧
    ∃ out : Output m n,run input=some ⟨m,n,out⟩ ∧
      (ExecPipeline.objective t.problem out.view:ℝ) ≤ EndpointConstant.rho*(OptimalEndpoint.optimum t h:ℝ) := by
  obtain ⟨h₁,h₂⟩ := comparable t
  obtain ⟨out,he,hc⟩ := StreamSolver.endpoint t h
  exact ⟨by rw [length]; omega,by rw [length]; omega,out,by simp only [run,read,Option.bind_some,he],hc⟩

#print axioms endpoint
end UFL.BinaryInput
