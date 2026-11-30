import UFL.CachedGraphWork
import UFL.ScoreWork
import UFL.RunBudget

/-! A source-level charged abstract machine. Non-oracle fees are the declared
    collection tariffs. Graph and adaptive objectives use measured evaluators
    that evaluate the real rational terms and return their operation counts. -/
namespace UFL.CachedExecution
open UFL.Controller UFL.RationalRun UFL.RunCache UFL.RunCounts UFL.RunBudget UFL.StepCounts
open UFL.NumericSchedule
open UFL.Complexity hiding Fits

def step (D : Fin m → Fin m → ℚ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n T r : ℕ) (stored : Frozen m J Δ) : Frozen m J Δ × ℕ :=
  let t := stored.view
  let p := cachedData t D d w R g s n r T
  let choice := UFL.ScoreWork.choice p
  let graph := UFL.CachedGraphWork.matrixCharge t D g (UFL.ClockCoefficients.taper n (UFL.Precision.clockRat n r s))
  let N := t.active.card
  let fees := (stepFootprint N J Δ n T (UFL.ArrayChooser.chooseStored p).calls (m*Δ)).arithmetic
  (freeze (advanceWith t p choice.view),fees+graph+choice.calls)

theorem step_state (D : Fin m → Fin m → ℚ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n T r : ℕ) (stored : Frozen m J Δ) :
    (step D d w R g s n T r stored).1 =
      let t := stored.view
      let p := cachedData t D d w R g s n r T
      freeze (advanceWith t p (UFL.ArrayChooser.chooseStored p).view) := by
  simp only [step,(UFL.ScoreWork.choice_spec _).1,(UFL.ArrayChooser.choose_spec _).1]

theorem step_cost (D : Fin m → Fin m → ℚ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n T r : ℕ) (stored : Frozen m J Δ) :
    (step D d w R g s n T r stored).2 ≤ 3*roundBoundOps (m*Δ) J Δ n T := by
  let t := stored.view
  let p := cachedData t D d w R g s n r T
  let P := UFL.ClockCoefficients.taper n (UFL.Precision.clockRat n r s)
  let N := t.active.card
  let C := (stepFootprint N J Δ n T (UFL.ArrayChooser.chooseStored p).calls (m*Δ)).arithmetic
  let K := roundBoundOps (m*Δ) J Δ n T
  have ha := active_cap t
  have hc : C≤K := by
    unfold C; rw [(UFL.ArrayChooser.choose_spec p).2]; exact step_arithmetic t p n T
  have hg := UFL.CachedGraphWork.matrix_charge t D g P
  have hh : N*UFL.TaperScan.scanCost N ≤ setupAllowance N J Δ n T := by unfold setupAllowance; omega
  have hs := (allowance_mono (J:=J) (Δ:=Δ) (n:=n) (T:=T) ha).1
  have h₀ : setupAllowance (m*Δ) J Δ n T ≤ K := by unfold K roundBoundOps; omega
  have h₁ := hg.trans (hh.trans (hs.trans h₀))
  have h₂ := (UFL.ScoreWork.choice_spec p).2
  have hk : 4*N*scoreCost N J N ≤ K := by
    have hscore : scoreCost N J N ≤ scoreAllowance (m*Δ) J := by
      apply (show scoreCost N J N ≤ scoreAllowance N J by unfold scoreAllowance; omega).trans
      exact (allowance_mono (J:=J) (Δ:=Δ) (n:=n) (T:=T) ha).2
    have ht : 4*N*scoreCost N J N ≤ 4*(m*Δ)*scoreAllowance (m*Δ) J := by gcongr
    exact ht.trans (by unfold K roundBoundOps; omega)
  have h₃ := h₂.trans hk
  change C+UFL.CachedGraphWork.matrixCharge t D g P+(UFL.ScoreWork.choice p).calls ≤ 3*K
  omega

def runMeter (D : Fin m → Fin m → ℚ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n T : ℕ) (init : State m J Δ) : ℕ → Frozen m J Δ × ℕ
  | 0 => (freeze init,0)
  | r+1 => let x := runMeter D d w R g s n T init r; let y := step D d w R g s n T r x.1
           (y.1,x.2+y.2)

theorem run_meter_spec (D : Fin m → Fin m → ℚ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n T : ℕ) (init : State m J Δ) (r : ℕ) :
    (runMeter D d w R g s n T init r).1 = frozenLoop D d w R g s n T init r ∧
      (runMeter D d w R g s n T init r).2 ≤ r*(3*roundBoundOps (m*Δ) J Δ n T) := by
  induction r with
  | zero => simp [runMeter,frozenLoop]
  | succ r ih =>
    have hc := step_cost D d w R g s n T r (runMeter D d w R g s n T init r).1
    constructor
    · simp only [runMeter,step_state,ih.1,frozenLoop]
    · simpa only [runMeter,Nat.add_mul,Nat.one_mul] using Nat.add_le_add ih.2 hc

theorem round_mono (J : ℕ) {M m D d n k T r : ℕ} (hm : m≤M) (hd : d≤D) (hn : k≤n) (ht : r≤T) :
    roundBoundOps m J d k r ≤ roundBoundOps M J D n T := by
  have h := allowance_mono (J:=J) (Δ:=d) (n:=k) (T:=r) hm
  have horder := Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left (Nat.add_le_add_right hn 3) 2)
  have htime := Nat.mul_le_mul_left 6 (Nat.add_le_add_right ht 1)
  have hgrid := Nat.mul_le_mul_left (20*(J+1))
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left hd M) 2) 3)
  have hh : setupAllowance M J d k r ≤ setupAllowance M J D n T :=
    Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add horder htime) _) hgrid) _) _
  have hfee := h.1.trans hh
  exact Nat.add_le_add (Nat.add_le_add hfee (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm) h.2))
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm 1)) (Nat.add_le_add_right hm 1))

theorem scheduled_meter (m J U : ℕ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (init : State m J (grid m U)) :
    let T := rounds m U
    let g := 1/(grid m U:ℚ)
    let s := 1/(stepDen m U:ℚ)
    let n := degree U T
    let e := runMeter (pairTable d) d w R g s n T init T
    e.1.view=runCached d w R g s n T init T ∧ e.2≤3*scheduleWork m J U := by
  let T := rounds m U
  let g : ℚ := 1/(grid m U:ℚ)
  let s : ℚ := 1/(stepDen m U:ℚ)
  have h := run_meter_spec (pairTable d) d w R g s (degree U T) T init T
  refine ⟨congrArg Frozen.view h.1,h.2.trans ?_⟩
  have hT : T ≤ roundBound m U := rounds_polynomial m U
  have hD : grid m U ≤ gridCap m U := grid_polynomial m U
  have hn : degree U T ≤ degree U (roundBound m U) := by unfold degree; gcongr
  have hh := round_mono J (Nat.mul_le_mul_left m hD) hD hn hT
  change T*(3*roundBoundOps (m*grid m U) J (grid m U) (degree U T) T) ≤
    3*(roundBound m U*roundBoundOps (m*gridCap m U) J (gridCap m U) (degree U (roundBound m U)) (roundBound m U))
  rw [Nat.mul_left_comm T 3]
  exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul hT hh)

end UFL.CachedExecution
