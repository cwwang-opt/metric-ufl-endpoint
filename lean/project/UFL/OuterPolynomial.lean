import UFL.OuterAssembly
import UFL.InputEnvelope

namespace UFL.OuterPolynomial
open UFL.PolynomialEnvelope UFL.UniformBudget

def scalar (b A k : Form) :=
  let H := k*(b+1)
  let gate := InputEnvelope.rational (H+1)+InputEnvelope.rational (H+2)+16*(H+3)
  k*A+k*gate+k*(4*(H+1))

def pick (N b A k L : Form) := L+N*(scalar b A (k+k+1)+2+L)

def terminal (m n D b A L : Form) :=
  let unit := pick n b A 1 L + (n*(m*m)+n+3)*L + L
  (n*D+m*(D*(m*D))+(n+m+4))*L+(n*(m*(scalar b A 5+2))+(n+2)*L)+
    n*unit+n*pick m b A 5 L

def greedy (m n b A L : Form) :=
  let near := 1+m*2
  let score := 1+n*(near+4+1)+1+1
  let pair := scalar b A (score+score+1)+2+2*(n+1)*L
  let check := scalar b A (score+1+1)+2+(n+1)*L
  let step := m*(m*pair)+L+check+L
  m*(scalar b A 3+2)+L+(m+1)*step

def envelope (m n D b A L central : Form) :=
  let near := 1+m*2
  let state := (1+m*(1+1))+(1+n*(near+1))+1
  let compare := scalar b A (state+state+1)+2+2*(n+2)*L
  let one := central+terminal m n D b A L+L+greedy m n b A L
  let scans := (2000*(m+1)+1)*(one+compare)+L
  n*L+scans+(n*pick m b A 1 L+(n+1)*L)

theorem exact_eval (m n b : ℕ) (D B A L C : Form) :
    (envelope .facilities .customers D B A L C).eval m n b =
      OuterAssembly.finishLimit m n (D.eval m n b) (B.eval m n b) (A.eval m n b) (L.eval m n b) (C.eval m n b) := rfl

def dataWidth (m base : Form) := base+3*(1000*(m+1))+5
def recordWidth (m n b : Form) := (m+n+2)*(2*b+m+n+5)
def reads (m n b : Form) := ((n+n+1)+(m+m+1))*recordWidth m n b
def layout (m n D b : Form) :=
  let M := 2+m+n+m*D+n*D+(2000*(m+1)+1)
  let W := recordWidth m n b+(M+1)
  (M+1)^2*((W*(3*M+3)+1)+(4*(M*(W+1))+2*W+1)+W+1)

def raw (C V : Form) :=
  let m := Form.facilities
  let n := Form.customers
  let D := polyRunBudgetGridCap m (polyPrepParamsInverse m)
  let b := dataWidth m .bits
  let L := layout m n D b
  envelope m n D b (reads m n b) L (C+V*L)

theorem finish_mono (m n b A : ℕ) {D E L P C F : ℕ} (hd : D≤E) (hl : L≤P) (hc : C≤F) :
    OuterAssembly.finishLimit m n D b A L C ≤ OuterAssembly.finishLimit m n E b A P F := by
  have pick (N k) : OuterChoice.chooseBudget N b A k L ≤ OuterChoice.chooseBudget N b A k P := by
    unfold OuterChoice.chooseBudget; gcongr
  have unit : OuterTerminal.packUnit m n b A L ≤ OuterTerminal.packUnit m n b A P := by
    unfold OuterTerminal.packUnit; gcongr <;> apply pick
  have term : OuterTerminal.limit m n D b A 5 L ≤ OuterTerminal.limit m n E b A 5 P := by
    unfold OuterTerminal.limit; gcongr <;> first | apply pick | exact unit
  have greed : OuterGreedy.runLimit m n b A L ≤ OuterGreedy.runLimit m n b A P := by
    unfold OuterGreedy.runLimit OuterGreedy.stepLimit OuterGreedy.checkCost OuterGreedy.pairCost; gcongr
  have cmp : OuterScan.compareLimit m n b A L ≤ OuterScan.compareLimit m n b A P := by
    unfold OuterScan.compareLimit; gcongr
  unfold OuterAssembly.finishLimit OuterScan.scanLimit OuterScan.oneLimit
  gcongr <;> first | exact term | exact cmp | exact greed | apply pick

theorem layout_mono (m n b : ℕ) {D G : ℕ} (hd : D ≤ G) :
    OuterAssembly.layoutPrice m n D b ≤ OuterAssembly.layoutPrice m n G b := by
  have slots : OuterAssembly.layoutSlots m n D ≤ OuterAssembly.layoutSlots m n G := by
    unfold OuterAssembly.layoutSlots; gcongr
  have field : OuterAssembly.layoutField m n D b ≤ OuterAssembly.layoutField m n G b :=
    Nat.add_le_add_left (Nat.add_le_add_right slots 1) _
  dsimp only [OuterAssembly.layoutPrice]
  gcongr

theorem raw_bound (m n base C V : ℕ) (c v : Form)
    (hc : C≤c.eval m n base) (hv : V≤v.eval m n base) :
    let D := ExecPipeline.gridSize m
    let b := OuterAssembly.width m base
    let L := OuterAssembly.layoutPrice m n D b
    OuterAssembly.finishLimit m n D b (OuterAssembly.accesses m n b) L (C+V*L) ≤
      (raw c v).eval m n base := by
  let G := RunBudget.gridCap m (PrepParams.inverse m)
  let D := ExecPipeline.gridSize m
  let b := OuterAssembly.width m base
  have hd : D≤G := Complexity.grid_polynomial .. 
  have hl := layout_mono m n b hd
  apply (finish_mono m n b (OuterAssembly.accesses m n b) hd hl
    (Nat.add_le_add hc (Nat.mul_le_mul hv hl))).trans_eq
  let mF := Form.facilities
  let nF := Form.customers
  let dF := polyRunBudgetGridCap mF (polyPrepParamsInverse mF)
  let bF := dataWidth mF .bits
  let lF := layout mF nF dF bF
  exact (exact_eval m n base dF bF (reads mF nF bF) lF (c+v*lF)).symm

theorem uniform (c v : Form) : ∃ K d : ℕ, ∀ m n base C V s : ℕ,
    m ≤ s → n ≤ s → base ≤ s → C ≤ c.eval m n base → V ≤ v.eval m n base →
    let D := ExecPipeline.gridSize m
    let b := OuterAssembly.width m base
    let L := OuterAssembly.layoutPrice m n D b
    OuterAssembly.finishLimit m n D b (OuterAssembly.accesses m n b) L (C+V*L) ≤ K*(s+1)^d := by
  refine ⟨(raw c v).weight,(raw c v).degree,?_⟩
  intro m n base C V s hm hn hb hc hv
  exact (raw_bound m n base C V c v hc hv).trans (bounded (raw c v) m n base s hm hn hb)

#print axioms UFL.OuterPolynomial.uniform
end UFL.OuterPolynomial
