import UFL.BinaryAdvance

/-! Composition of bit-evaluated selection and successor construction across
    all rounds. The supplier is charged separately, so a concrete realized
    table builder can be substituted without changing the control flow. -/
namespace UFL.BinaryRounding
open UFL.RunCache UFL.RationalRun UFL.Controller UFL.RunHeights

structure Supplied (ideal : Data N J) (u B V : ℕ) where
  data : Data N J
  binary : ℕ
  visits : ℕ
  same : data=ideal
  size : Bounded data u
  binary_le : binary ≤ B
  visits_le : visits ≤ V

def stageBits (M J u : ℕ) := BinaryChooser.choiceBudget M J M u+
  J*(M*BinaryAdvance.guardBudget u+RationalWork.allowance (u+1))

def stageVisits (M J Δ : ℕ) := (M+Δ)^2+J*M^2

theorem allowance_mono {v w : ℕ} (h : v ≤ w) : RationalWork.allowance v ≤ RationalWork.allowance w := by
  unfold RationalWork.allowance BinaryNormalize.allowance BinaryWork.pairCost BinaryWork.passCost; gcongr

theorem choice_mono (J M u : ℕ) {N : ℕ} (h : N ≤ M) :
    BinaryChooser.choiceBudget N J M u ≤ BinaryChooser.choiceBudget M J M u := by
  have hw : RationalWork.allowance (7*(N+u+1)+1) ≤ RationalWork.allowance (7*(M+u+1)+1) :=
    allowance_mono (by omega)
  unfold BinaryChooser.choiceBudget BinaryChooser.pivotBudget BinaryChooser.bitBudget BinaryChooser.weightBudget
    BinaryChooser.scoreBudget BinaryChooser.vectorBudget BinaryChooser.prepBudget StepCounts.scoreCost
  gcongr

structure Receipt (ideal : State m J Δ) (B V : ℕ) where
  current : Frozen m J Δ
  binary : ℕ
  visits : ℕ
  same : current.view=ideal
  binary_le : binary ≤ B
  visits_le : visits ≤ V

def origin (init : State m J Δ) : Receipt init 0 0 := ⟨freeze init,0,0,view_freeze _,le_rfl,le_rfl⟩

def transition (t : State m J Δ) (ideal : Data t.active.card J) (u B V : ℕ) (feed : Supplied ideal u B V) :
    Receipt (advanceWith t ideal ideal.choose) (B+stageBits (m*Δ) J u) (V+stageVisits (m*Δ) J Δ) :=
  let hN := RunCounts.active_cap t
  let c := BinaryChooser.choose feed.data u (m*Δ) feed.size hN
  let a := BinaryAdvance.advance t feed.data u feed.size c
  have hc := BinaryChooser.choose_spec feed.data u (m*Δ) feed.size hN
  have ha := BinaryAdvance.advance_spec t feed.data u feed.size c
  have hcost := hc.2.trans (choice_mono J (m*Δ) u hN)
  have hadd : a.binary ≤ J*((m*Δ)*BinaryAdvance.guardBudget u+RationalWork.allowance (u+1)) :=
    ha.2.1.trans (by gcongr)
  have hv : a.comparisons ≤ stageVisits (m*Δ) J Δ := ha.2.2.trans (by unfold stageVisits; gcongr)
  ⟨a.frozen,feed.binary+(c.calls+a.binary),feed.visits+a.comparisons,by rw [ha.1,hc.1,feed.same],
   Nat.add_le_add feed.binary_le (Nat.add_le_add hcost hadd),Nat.add_le_add feed.visits_le hv⟩

/-- History appears only in the dependent specification. A provider receives
    the actual previously materialized state; equality to the reference is an
    erased proof. -/
def forward (D : Fin m → Fin m → ℚ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n T u B V : ℕ) (init : State m J Δ)
    (supply : (r : ℕ) → r < T → (t : State m J Δ) → t=loop D d w R g s n T init r →
      Supplied (cachedData t D d w R g s n r T) u B V) :
    (fuel r : ℕ) → r+fuel ≤ T → Receipt (loop D d w R g s n T init r)
      (r*(B+stageBits (m*Δ) J u)) (r*(V+stageVisits (m*Δ) J Δ)) → Receipt (loop D d w R g s n T init (r+fuel))
      ((r+fuel)*(B+stageBits (m*Δ) J u)) ((r+fuel)*(V+stageVisits (m*Δ) J Δ))
  | 0,_,_,prev => prev
  | k+1,r,hr,prev =>
    let t := prev.current.view
    let ref := cachedData t D d w R g s n r T
    let next := transition t ref u B V (supply r (by omega) t prev.same)
    let after : Receipt (loop D d w R g s n T init (r+1)) ((r+1)*(B+stageBits (m*Δ) J u))
      ((r+1)*(V+stageVisits (m*Δ) J Δ)) := ⟨next.current,prev.binary+next.binary,prev.visits+next.visits,
     next.same.trans (congrArg (fun st ↦ let p := cachedData st D d w R g s n r T; advanceWith st p p.choose) prev.same),
     by simpa [Nat.add_mul] using Nat.add_le_add prev.binary_le next.binary_le,
     by simpa [Nat.add_mul] using Nat.add_le_add prev.visits_le next.visits_le⟩
    have result := forward D d w R g s n T u B V init supply k (r+1) (by omega) after
    by simpa only [Nat.succ_add,Nat.add_succ] using result

def run (D : Fin m → Fin m → ℚ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n T u B V : ℕ) (init : State m J Δ)
    (supply : (r : ℕ) → r < T → (t : State m J Δ) → t=loop D d w R g s n T init r →
      Supplied (cachedData t D d w R g s n r T) u B V) (r : ℕ) (hr : r ≤ T) :
    Receipt (loop D d w R g s n T init r) (r*(B+stageBits (m*Δ) J u)) (r*(V+stageVisits (m*Δ) J Δ)) := by
  let seed : Receipt (loop D d w R g s n T init 0) (0*(B+stageBits (m*Δ) J u)) (0*(V+stageVisits (m*Δ) J Δ)) :=
    ⟨freeze init,0,0,view_freeze _,Nat.zero_le _,Nat.zero_le _⟩
  simpa only [Nat.zero_add] using forward D d w R g s n T u B V init supply r 0 (by omega) seed

theorem execution (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n T u B V : ℕ) (init : State m J Δ)
    (supply : (r : ℕ) → r < T → (t : State m J Δ) → t=loop (pairTable d) d w R g s n T init r →
      Supplied (cachedData t (pairTable d) d w R g s n r T) u B V) (r : ℕ) (hr : r ≤ T) :
    let out := run (pairTable d) d w R g s n T u B V init supply r hr
    out.current.view=runCached d w R g s n T init r ∧
      out.binary ≤ r*(B+stageBits (m*Δ) J u) ∧ out.visits ≤ r*(V+stageVisits (m*Δ) J Δ) :=
  ⟨(run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).same.trans (frozen_eq _ _ _ _ _ _ _ _ _ _).symm,
   (run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).binary_le,(run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).visits_le⟩

end UFL.BinaryRounding
