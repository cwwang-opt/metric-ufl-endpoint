import UFL.OuterAssembly
import UFL.OuterPrice
import UFL.RealizedRounding

/-! Run each scale with the caller's already materialized LP data. The scaled
    fees are evaluated once per site into an explicit vector before rounding. -/
namespace UFL.OuterShared
open UFL.OuterWord UFL.ExecPipeline UFL.RationalProblem UFL.BoundaryMeter
open UFL.ScoreBits
open scoped BigOperators
variable {m n b A : ℕ}

structure FeeTable (w : Fin m → ℚ) where
  values : Vector ℚ m
  cost : ℕ
  same : ∀ i,values.get i=w i

@[noinline] def fees {w : Fin m → ℚ} (forms : ∀ i,Form b A (w i) 5) : FeeTable w :=
  let rows := Vector.ofFn (fun i ↦ eval (forms i))
  let vals := rows.map Work.value
  ⟨vals,∑ i,(rows.get i).ticks,fun i ↦ by
    simpa only [vals,rows,Vector.get_eq_getElem,Vector.getElem_map,Vector.getElem_ofFn] using
      (eval_spec (forms i)).1⟩

theorem fees_cost {w : Fin m → ℚ} (forms : ∀ i,Form b A (w i) 5) :
    (fees forms).cost ≤ m*budget b A 5 := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ (eval_spec (forms i)).2)
  simpa only [fees,Vector.get_eq_getElem,Vector.getElem_ofFn,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] using h

def coreBits (m n raw : ℕ) :=
  let U := PrepParams.inverse m
  RealizedRounding.binaryBudget m n (gridSize m) U (Complexity.rounds m U) raw

def coreVisits (m n : ℕ) := RealizedRounding.visitBudget m n (gridSize m) (Complexity.rounds m (PrepParams.inverse m))

def stageLimit (m n raw b A layout visitPrice : ℕ) :=
  m*budget b A 5+(m+1)*layout+coreBits m n raw+coreVisits m n*visitPrice

@[noinline] def packedRound (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v)
    (w : Fin m → ℚ) (raw : ℕ) (hd : ∀ j i,Fits (p.d j i) raw) (hw : ∀ i,Fits (w i) raw)
    (hr : ∀ j,Fits (P.R j) raw) (hg : Fits (1/(gridSize m:ℚ)) raw)
    (hs : Fits (1/(Complexity.stepDen m (PrepParams.inverse m):ℚ)) raw) :
    BinaryRounding.Receipt (runState p P w) (coreBits m n raw) (coreVisits m n) :=
  let U := PrepParams.inverse m
  let T := Complexity.rounds m U
  RealizedRounding.executeRounds p.d w P.R (1/(gridSize m:ℚ)) (1/(Complexity.stepDen m U:ℚ))
    U T raw P.A P.S hd hw hr hg hs

def readout {m n D C V : ℕ} {ideal : RationalRun.State m n D} (out : BinaryRounding.Receipt ideal C V)
    (startup layout price : ℕ) : Work (Finset (Fin m × Fin D)) :=
  ⟨out.current.view.active,startup+(m+1)*layout+out.binary+out.visits*price⟩

theorem readout_spec {m n D C V : ℕ} {ideal target : RationalRun.State m n D}
    (out : BinaryRounding.Receipt ideal C V) (e : ideal=target)
    (startup cap layout price : ℕ) (hc : startup ≤ cap) :
    (readout out startup layout price).value=target.active ∧
    (readout out startup layout price).ticks ≤ cap+(m+1)*layout+C+V*price :=
  ⟨congrArg RationalRun.State.active (out.same.trans e),
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hc _) out.binary_le) (Nat.mul_le_mul_right _ out.visits_le)⟩

attribute [local irreducible] packedRound readout fees ExecPipeline.runState

@[noinline] def stage (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v)
    (w : Fin m → ℚ) (forms : ∀ i,Form b A (w i) 5) (raw layout visitPrice : ℕ)
    (hd : ∀ j i,Fits (p.d j i) raw) (hw : ∀ i,Fits (w i) raw) (hr : ∀ j,Fits (P.R j) raw)
    (hg : Fits (1/(gridSize m:ℚ)) raw) (hs : Fits (1/(Complexity.stepDen m (PrepParams.inverse m):ℚ)) raw) :
    Work (Finset (Fin m × Fin (gridSize m))) :=
  let xs := fees forms
  let out := packedRound p P xs.values.get raw hd (fun i ↦ (xs.same i).symm ▸ hw i) hr hg hs
  readout out xs.cost layout visitPrice

theorem stage_spec (p : Instance m n) {v : LPMatrix.Var m n → ℚ} (P : Prepared p v)
    (w : Fin m → ℚ) (forms : ∀ i,Form b A (w i) 5) (raw layout visitPrice : ℕ)
    (hd : ∀ j i,Fits (p.d j i) raw) (hw : ∀ i,Fits (w i) raw) (hr : ∀ j,Fits (P.R j) raw)
    (hg : Fits (1/(gridSize m:ℚ)) raw) (hs : Fits (1/(Complexity.stepDen m (PrepParams.inverse m):ℚ)) raw) :
    (stage p P w forms raw layout visitPrice hd hw hr hg hs).value = (runState p P w).active ∧
    (stage p P w forms raw layout visitPrice hd hw hr hg hs).ticks ≤ stageLimit m n raw b A layout visitPrice := by
  let xs := fees forms
  let out := packedRound p P xs.values.get raw hd (fun i ↦ (xs.same i).symm ▸ hw i) hr hg hs
  have he : runState p P xs.values.get=runState p P w := congrArg (fun f ↦ runState p P f) (funext xs.same)
  exact readout_spec out he xs.cost (m*budget b A 5) layout visitPrice (fees_cost forms)

end UFL.OuterShared
