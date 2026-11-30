import UFL.OuterScan
import UFL.BoundaryHeight
import UFL.WordAddresses

namespace UFL.OuterAssembly
open Finset UFL.OuterWord UFL.BoundaryMeter UFL.ExecPipeline UFL.RationalProblem UFL.DensePipeline
open UFL.DenseEndpoint UFL.ScoreBits UFL.RatHeight
open scoped BigOperators
variable {m n b A : ℕ}

structure RawInputs (D F R W : Type) (H : Prop) where
  dist : D
  fee : F
  radius : R
  five : H
  weighted : W

abbrev Inputs (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (b A : ℕ) :=
  RawInputs (∀ j i,Form b A (p.d j i) 1) (∀ i,Form b A (p.fee i) 1) (∀ j,Form b A (P.R j) 1)
    (∀ k∈OuterScan.indices m,∀ i,Form b A (ScaleGrid.factor (m+1) k*p.fee i) 5) (Fits 5 b)

def width (m base : ℕ) := base + 3*ScaleGrid.denom (m+1) + 5
def record (m n b : ℕ) := (m+n+2)*(2*b+m+n+5)
def accesses (m n b : ℕ) := ((n+n+1)+(m+m+1))*record m n b

@[noinline] def fromVectors (t : Table m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared t.problem v)
    (radii : Vector ℚ n) (re : ∀ j,radii.get j=P.R j) (base : ℕ) (hd : ∀ j i,Fits (t.problem.d j i) base) (hf : ∀ i,Fits (t.problem.fee i) base)
    (hr : ∀ j,Fits (P.R j) base) : Inputs t.problem P (width m base) (accesses m n (width m base)) := by
  let b := width m base
  let W := record m n b
  let A := accesses m n b
  have hb : base ≤ b := by dsimp [b,width]; omega
  have hden : 3*ScaleGrid.denom (m+1) ≤ b := by dsimp [b,width]; omega
  have hpow : b ≤ 2^b := Nat.le_of_lt Nat.lt_two_pow_self
  have hm : (m+m+1)*W ≤ A := Nat.mul_le_mul_right W (Nat.le_add_left _ _)
  have hn : (n+n+1)*W ≤ A := Nat.mul_le_mul_right W (Nat.le_add_right _ _)
  let dist := fun j i ↦ matrixLeaf t.distances j i (fits_mono (hd j i) hb) W (Nat.le_refl A)
  let fee := fun i ↦ vectorLeaf t.fees i (fits_mono (hf i) hb) W hm
  let rad := fun j ↦ (re j) ▸ vectorLeaf radii j ((re j).symm ▸ fits_mono (hr j) hb) W hn
  have five : Fits 5 b := nat_fits 5 b ((by dsimp [b,width]; omega : 5≤b).trans hpow)
  refine ⟨dist,fee,rad,five,?_⟩
  intro k hk i
  have ku := (Finset.mem_Icc.mp (OuterScan.index_mem hk)).2
  have kd : ScaleGrid.denom (m+1) ≤ 3*ScaleGrid.denom (m+1) := by omega
  let num := constant (A:=A) (k:ℚ) (nat_fits k b (ku.trans (hden.trans hpow)))
  let den := constant (A:=A) (ScaleGrid.denom (m+1):ℚ) (nat_fits _ b (kd.trans (hden.trans hpow)))
  exact node .mul (node .div num den) (fee i)

@[noinline] def fromTable (t : Table m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared t.problem v)
    (base : ℕ) (hd : ∀ j i,Fits (t.problem.d j i) base) (hf : ∀ i,Fits (t.problem.fee i) base)
    (hr : ∀ j,Fits (P.R j) base) : Inputs t.problem P (width m base) (accesses m n (width m base)) :=
  fromVectors t P (Vector.ofFn P.R) (fun j ↦ by simp [Vector.get_eq_getElem]) base hd hf hr

/-- A conservative record-store price for one full collection operation. The
    caller can instead supply a verified tighter layout for its collection representation. -/
def layoutSlots (m n D : ℕ) := 2+m+n+m*D+n*D+(2000*(m+1)+1)
def layoutField (m n D b : ℕ) := record m n b+(layoutSlots m n D+1)

def layoutPrice (m n D b : ℕ) :=
  let M := layoutSlots m n D
  let W := layoutField m n D b
  (M+1)^2*((W*(3*M+3)+1)+(4*(M*(W+1))+2*W+1)+W+1)

/-- Every valid quadratic batch of addressed word operations fits one layout
    charge. The compact binary cursors are decoded and the entire tape is copied. -/
theorem collection_replay (m n D b : ℕ) (ops : List WordStore.BinaryRequest) (s : List WordStore.Word)
    (cap : s.length=layoutSlots m n D) (stored : ∀ w∈s,w.length≤layoutField m n D b)
    (indices : ∀ r∈ops,r.address.length ≤ layoutField m n D b ∧ BinaryWords.val r.address < layoutSlots m n D)
    (writes : ∀ r∈ops,∀ w∈r.write,w.length ≤ layoutField m n D b)
    (count : ops.length≤(layoutSlots m n D+1)^2) :
    (WordStore.runBinary ops (WordStore.wire s)).ticks ≤ layoutPrice m n D b := by
  let M := layoutSlots m n D
  let W := layoutField m n D b
  obtain ⟨_,_,_,_,_,h⟩ := WordStore.binary_execution_bound M W W ops s cap stored indices writes
  let u := (W*(3*M+3)+1)+(4*(M*(W+1))+2*W+1)
  have hu : u ≤ u+W+1 := by omega
  exact h.trans (Nat.mul_le_mul count hu)

/-- The flat-tape access term used in this price has an actual read/write implementation. -/
theorem tape_access (pre : List WordStore.Word) (x : WordStore.Word) (tail : List WordStore.Word)
    (new : Option WordStore.Word) (M W : ℕ) (hm : (pre++x::tail).length≤M)
    (hw : ∀ z∈pre++x::tail,z.length≤W) (hn : (new.getD x).length≤W) :
    (WordStore.access (List.replicate pre.length ()) new (WordStore.wire (pre++x::tail))).ticks
      ≤ 4*(M*(W+1))+2*W := WordStore.access_bound pre x tail new M W hm hw hn

def discharge (p : Instance m n) (f : ∀ j i,Form b A (p.d j i) 1) (layout : ℕ)
    (s : SetGreedy.State m) : Work (Output m n) :=
  let rows := Vector.ofFn (fun j ↦ OuterChoice.choose (f j) s.sites s.nonempty layout)
  let assign := rows.map Work.value
  have e (j) : assign.get j=ExecTerminal.assignment p.d s.sites s.nonempty j := by
    rcases j with ⟨i,hi⟩
    simpa only [assign,rows,Vector.get_eq_getElem,Vector.getElem_map,Vector.getElem_ofFn,ExecTerminal.assignment] using
      (OuterChoice.choose_spec (f ⟨i,hi⟩) s.sites s.nonempty layout).1
  let out : Output m n := ⟨s.sites,assign,fun j ↦ by rw [e]; exact (ExecTerminal.assigned p.d _ s.nonempty j).1⟩
  ⟨out,(∑ j,(rows.get j).ticks)+(n+1)*layout⟩

private theorem equal_output (x y : Output m n) (hs : x.sites=y.sites)
    (ha : x.assignments=y.assignments) : x=y := by
  cases x; cases y
  simp_all only [Output.mk.injEq,and_self]

theorem discharge_spec (p : Instance m n) (f : ∀ j i,Form b A (p.d j i) 1)
    (layout : ℕ) (s : SetGreedy.State m) :
    (discharge p f layout s).value=pack (solution p s) ∧
    (discharge p f layout s).ticks ≤ n*OuterChoice.chooseBudget m b A 1 layout+(n+1)*layout := by
  constructor
  · apply equal_output (discharge p f layout s).value (pack (solution p s)) rfl
    apply Vector.ext
    intro i hi
    simpa only [discharge,pack,solution,Vector.getElem_map,Vector.getElem_ofFn,ExecTerminal.assignment] using
      (OuterChoice.choose_spec (f ⟨i,hi⟩) s.sites s.nonempty layout).1
  · have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ ↦
      (OuterChoice.choose_spec (f j) s.sites s.nonempty layout).2)
    simpa only [discharge,Vector.get_eq_getElem,Vector.getElem_ofFn,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul] using Nat.add_le_add_right h ((n+1)*layout)

def finish (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (hm : 0 < m)
    (data : Inputs p P b A) (layout : ℕ)
    (act : ∀ k, k∈OuterScan.indices m → Work (Finset (Fin m × Fin (gridSize m)))) : Work (Output m n) :=
  let r := OuterScan.scan p P hm data.dist data.fee data.radius data.five layout data.weighted act
  let o := discharge p data.dist layout r.value
  ⟨o.value,n*layout+r.ticks+o.ticks⟩

def finishLimit (m n D b A layout central : ℕ) := n*layout + OuterScan.scanLimit m n D b A layout central+
  (n*OuterChoice.chooseBudget m b A 1 layout+(n+1)*layout)

theorem finish_spec (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v) (hm : 0 < m)
    (data : Inputs p P b A) (layout central : ℕ)
    (act : ∀ k, k∈OuterScan.indices m → Work (Finset (Fin m × Fin (gridSize m))))
    (he : ∀ k (hk : k∈OuterScan.indices m),(act k hk).value=(runState p P (fun i ↦ ScaleGrid.factor (m+1) k*p.fee i)).active)
    (hc : ∀ k (hk : k∈OuterScan.indices m),(act k hk).ticks≤central) :
    (finish p P hm data layout act).value=pack (solution p (ExecPipeline.scan p P hm)) ∧
    (finish p P hm data layout act).ticks≤finishLimit m n (gridSize m) b A layout central := by
  let r := OuterScan.scan p P hm data.dist data.fee data.radius data.five layout data.weighted act
  obtain ⟨er,cr⟩ := OuterScan.scan_spec p P hm data.dist data.fee data.radius data.five layout central data.weighted act he hc
  obtain ⟨eo,co⟩ := discharge_spec p data.dist layout r.value
  exact ⟨eo.trans (congrArg (fun s ↦ pack (solution p s)) er),Nat.add_le_add (Nat.add_le_add_left cr (n*layout)) co⟩

end UFL.OuterAssembly
