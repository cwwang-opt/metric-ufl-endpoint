import UFL.BinaryChooser
import UFL.PhysicalCollections

/-! Materialized successor computed from the bit-evaluated guard and cap tests. -/
namespace UFL.BinaryAdvance
open UFL.Controller UFL.DeRand UFL.RationalRun UFL.RunCache UFL.SlotKernels UFL.RunHeights
open UFL.ArrayChooser Finset

structure UpdatedRow (m Δ : ℕ) where
  kept : Finset (Slot m Δ)
  cap : ℚ
  binary : ℕ
  comparisons : ℕ

@[noinline] def finishGuards (tests : _root_.Vector (Bool × ℕ) N) (idx : Fin N → Slot m Δ)
    (v : DeRand.Vector N) (cap : ℚ × ℕ) : UpdatedRow m Δ :=
  let known := (List.finRange N).filter (fun i ↦ tests[i.val].1 && decide (v i=1))
  let kept := unique (known.map idx)
  ⟨kept.1.toFinset,cap.1,(∑ i : Fin N, tests[i.val].2)+cap.2,kept.2⟩

@[noinline] def row (p : Data N J) (u : ℕ) (hp : Bounded p u) (idx : Fin N → Slot m Δ) (h : Fin N)
    (v : DeRand.Vector N) (j : Fin J) : UpdatedRow m Δ :=
  finishGuards (_root_.Vector.ofFn (fun i ↦ RationalSetupCost.keep p u hp (some h) j i)) idx v
    (RationalSetupCost.capValue p u (some h) j)

def guardBudget (u : ℕ) := RationalWork.allowance (u+1)+RationalWork.allowance (2*u+1)

theorem row_spec (p : Data N J) (u : ℕ) (hp : Bounded p u) (idx : Fin N → Slot m Δ) (h : Fin N)
    (v : DeRand.Vector N) (j : Fin J) :
    let out := row p u hp idx h v j
    out.kept=(univ.filter (fun i ↦ p.keep (some h) j i=true ∧ v i=1)).image idx ∧
      out.cap=p.newCap (some h) j ∧ out.binary ≤ N*guardBudget u+RationalWork.allowance (u+1) ∧
      out.comparisons ≤ N^2 := by
  let f := fun i ↦ RationalSetupCost.keep p u hp (some h) j i
  let ids := (List.finRange N).filter (fun i ↦ (f i).1 && decide (v i=1))
  have he : ids=(List.finRange N).filter (fun i ↦ decide (p.keep (some h) j i=true ∧ v i=1)) := by
    apply List.filter_congr; intro i _; simp [f,(RationalSetupCost.keep_spec p u hp (some h) j i).1]
  have hset := PhysicalCollections.retained_spec p idx (some h) v j
  have hh : (∑ i : Fin N, (f i).2) ≤ N*guardBudget u := by
    calc
      _ ≤ ∑ _i : Fin N, guardBudget u := Finset.sum_le_sum fun i _ ↦ (RationalSetupCost.keep_spec _ _ _ _ _ _).2
      _ = _ := by simp
  have hcap := RationalSetupCost.cap_spec p u hp (some h) j
  have kept_eq : (unique (ids.map idx)).1.toFinset=(univ.filter (fun i ↦ p.keep (some h) j i=true ∧ v i=1)).image idx := by
    rw [he]; exact hset.1
  have kept_bound : (unique (ids.map idx)).2 ≤ N^2 := by rw [he]; exact hset.2
  simpa [row,finishGuards,PhysicalCollections.retainedList,f,ids] using
    (show (unique (ids.map idx)).1.toFinset=_ ∧ _ ∧ _ ∧ (unique (ids.map idx)).2 ≤ N^2 from
      ⟨kept_eq,hcap.1,Nat.add_le_add hh hcap.2,kept_bound⟩)

structure Update (m J Δ : ℕ) where
  frozen : Frozen m J Δ
  binary : ℕ
  comparisons : ℕ

@[noinline] def finishRows (live : List (Slot m Δ) × ℕ) (rows : _root_.Vector (UpdatedRow m Δ) J) : Update m J Δ :=
  ⟨⟨live.1.toFinset,rows.map UpdatedRow.kept,rows.map UpdatedRow.cap⟩,
    ∑ j : Fin J, rows[j.val].binary,live.2+∑ j : Fin J, rows[j.val].comparisons⟩

@[noinline] def advance (t : State m J Δ) (p : Data t.active.card J) (u : ℕ) (hp : Bounded p u)
    (out : Selection t.active.card) : Update m J Δ :=
  match out.pivot with
  | none => ⟨freeze t,0,0⟩
  | some h =>
    let idx := sortedIndex t
    let ids := fun i ↦ (idx i).val
    let live := PhysicalCollections.activeList ids (read out.bits) (idx h).val.1
    let rows := _root_.Vector.ofFn (fun j ↦ row p u hp ids h (read out.bits) j)
    finishRows live rows

theorem advance_spec (t : State m J Δ) (p : Data t.active.card J) (u : ℕ) (hp : Bounded p u)
    (out : Selection t.active.card) :
    let N := t.active.card
    let a := advance t p u hp out
    a.frozen.view=advanceWith t p out.view ∧ a.binary ≤ J*(N*guardBudget u+RationalWork.allowance (u+1)) ∧
      a.comparisons ≤ (N+Δ)^2+J*N^2 := by
  cases hh : out.pivot with
  | none => simp [advance,advanceWith,Selection.view,hh,view_freeze]
  | some h =>
    let ids := fun i ↦ (sortedIndex t i).val
    let c := fun j ↦ row p u hp ids h (read out.bits) j
    let rs := row_spec p u hp ids h (read out.bits)
    have hl := PhysicalCollections.active_list_spec ids (read out.bits) (ids h).1
    have hc : (∑ j : Fin J, (c j).binary) ≤ J*(t.active.card*guardBudget u+RationalWork.allowance (u+1)) := by
      calc
        _ ≤ ∑ _j : Fin J, (t.active.card*guardBudget u+RationalWork.allowance (u+1)) := Finset.sum_le_sum fun j _ ↦ (rs j).2.2.1
        _ = _ := by simp
    have hs : (∑ j : Fin J, (c j).comparisons) ≤ J*t.active.card^2 := by
      calc
        _ ≤ ∑ _j : Fin J, t.active.card^2 := Finset.sum_le_sum fun j _ ↦ (rs j).2.2.2
        _ = _ := by simp
    refine ⟨?_,?_,?_⟩
    · simp only [advance,finishRows,hh,Frozen.view,advanceWith,Selection.view,table_eq,State.mk.injEq]
      refine ⟨hl.1,funext (fun j ↦ ?_),funext (fun j ↦ ?_)⟩
      · simpa [Vector.get_eq_getElem,c,ids] using (rs j).1
      · simpa [Vector.get_eq_getElem,c,ids] using (rs j).2.1
    · simpa [advance,finishRows,hh,c,ids] using hc
    · simpa [advance,finishRows,hh,c,ids] using Nat.add_le_add hl.2 hs

end UFL.BinaryAdvance
