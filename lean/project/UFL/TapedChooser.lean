import UFL.TapedBits
import UFL.TapePivots
import UFL.BinaryRounding

namespace UFL.TapedChooser
open UFL.TapedBits UFL.BinaryChooser UFL.BinaryRounding UFL.ArrayChooser UFL.Controller UFL.RunHeights

def tapeFee (N J u : ℕ) := N*(2*ScoreTape.lookupFee N J u)+N*phaseFee N J u

def choose (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) : Selection N × ℕ :=
  let z := TapePivots.search p u M hp hN (List.finRange N) none
  let v := initial p u hp z.value
  let frame := Frame.mk v.bits (BitTapeStore.boot v.bits.array (2*u+1))
  let x := go p u M hp hN z.value (List.finRange N) frame
  (⟨z.value,x.frame.bits.array,z.binary+v.cells+x.binary⟩,z.tapeTicks+x.tapeTicks)

theorem choice (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M) :
    let c := choose p u M hp hN
    c.1.view=p.choose ∧ c.1.calls ≤ choiceBudget N J M u ∧ c.2 ≤ tapeFee N J u := by
  let z := TapePivots.search p u M hp hN (List.finRange N) none
  let v := initial p u hp z.value
  let frame := Frame.mk v.bits (BitTapeStore.boot v.bits.array (2*u+1))
  let x := go p u M hp hN z.value (List.finRange N) frame
  have hr := TapedBits.run p u M hp hN z.value (List.finRange N) frame
  have hs := TapePivots.search_spec p u M hp hN (List.finRange N) none
  have hz : z.value=p.pivot := hs.1
  refine ⟨?_,?_,?_⟩
  · change (z.value,read x.frame.bits.array)=p.choose
    rw [hr.1,(fix_spec _ _ _).1]; change (z.value,DeRand.greedyBy _ _ (read v.bits.array))=_
    rw [v.correct,hz]; rfl
  · change z.binary+v.cells+x.binary ≤ _
    have hh := Nat.add_le_add (Nat.add_le_add hs.2.1 v.limited) hr.2.2.1
    simpa only [List.length_finRange,choiceBudget] using hh
  · change z.tapeTicks+x.tapeTicks ≤ _
    simpa only [List.length_finRange,tapeFee] using Nat.add_le_add hs.2.2 hr.2.2.2

theorem ticks_mono {N M : ℕ} (h : N ≤ M) (J u : ℕ) : tapeFee N J u ≤ tapeFee M J u := by
  unfold tapeFee phaseFee ScoreTape.lookupFee StepCounts.scoreCost BitTapeStore.charge copyFee; gcongr

def advance (t : RationalRun.State m J Δ) (ideal : Data t.active.card J) (u B V : ℕ)
    (inbox : Supplied ideal u B V) :
    Receipt (RunCache.advanceWith t ideal ideal.choose) (B+stageBits (m*Δ) J u)
      (V+stageVisits (m*Δ) J Δ+tapeFee (m*Δ) J u) :=
  let hN := RunCounts.active_cap t
  let c := choose inbox.data u (m*Δ) inbox.size hN
  let x := BinaryAdvance.advance t inbox.data u inbox.size c.1
  let hc := choice inbox.data u (m*Δ) inbox.size hN
  let hx := BinaryAdvance.advance_spec t inbox.data u inbox.size c.1
  have hc' := hc.2.1.trans (choice_mono J (m*Δ) u hN)
  have hx' : x.binary ≤ J*((m*Δ)*BinaryAdvance.guardBudget u+RationalWork.allowance (u+1)) := hx.2.1.trans (by gcongr)
  have hv : x.comparisons ≤ stageVisits (m*Δ) J Δ := hx.2.2.trans (by unfold stageVisits; gcongr)
  have eqChoice : c.1.view=inbox.data.choose := hc.1
  have eqState := (congrArg (RunCache.advanceWith t inbox.data) eqChoice).trans
    (congrArg (fun action ↦ RunCache.advanceWith t action action.choose) inbox.same)
  ⟨x.frozen,inbox.binary+(c.1.calls+x.binary),inbox.visits+x.comparisons+c.2,hx.1.trans eqState,
    Nat.add_le_add inbox.binary_le (Nat.add_le_add hc' hx'),Nat.add_le_add (Nat.add_le_add inbox.visits_le hv)
      (hc.2.2.trans (ticks_mono hN J u))⟩

end UFL.TapedChooser
