import UFL.ColumnLabels
import UFL.PhaseSupplier

namespace UFL.CentralColumns
open UFL.ColumnAssembly UFL.RationalRun UFL.RunCache UFL.ScalarProgram

def materialize (g P : ℚ) (d : Fin m → ℚ) (tag : I → Fin m) (sites : List I) (z : Bool) (i : I) : Expr × ℕ :=
  let shape := assemble 3 4 (fun j ↦ ColumnLabels.label (tag j)) sites z i
  let real := ColumnLabels.fill g P d shape.tree
  let N := sites.length
  (real.1,tariff shape.nodes (shape.distanceReads+real.2) shape.listSlots (N^2) N)

def allowance (N : ℕ) := perCell N+CompiledColumn.lengthBound N*(N^2+2*N+1)

theorem materialized (g P : ℚ) (d : Fin m → ℚ) (tag : I → Fin m) (sites : List I) (z : Bool) (i : I) :
    (materialize g P d tag sites z i).1=CompiledColumn.program g P (fun j ↦ d (tag j)) sites z i ∧
      (materialize g P d tag sites z i).2 ≤ allowance sites.length := by
  let N := sites.length
  let shape := assemble 3 4 (fun j ↦ ColumnLabels.label (tag j)) sites z i
  let real := ColumnLabels.fill g P d shape.tree
  obtain ⟨he,_,hn,hr,hl⟩ := assembly 3 4 (fun j ↦ ColumnLabels.label (tag j)) sites z i
  change shape.tree=_ at he
  change shape.nodes ≤ CompiledColumn.lengthBound N at hn
  change shape.distanceReads=gaps N at hr
  change shape.listSlots=lists N at hl
  have h := ColumnLabels.tagged g P d tag sites z i
  have rr : real.1=CompiledColumn.program g P (fun j ↦ d (tag j)) sites z i ∧ real.2 ≤ CompiledColumn.lengthBound N := by
    dsimp only [real]; rw [he]; exact h
  refine ⟨rr.1,?_⟩
  change tariff shape.nodes (shape.distanceReads+real.2) shape.listSlots (N^2) N ≤ allowance N
  rw [hr,hl]
  calc
    _ ≤ tariff (CompiledColumn.lengthBound N) (gaps N+CompiledColumn.lengthBound N) (lists N) (N^2) N := by
      unfold tariff; gcongr <;> first | exact hn | exact rr.2
    _ = _ := by unfold tariff allowance perCell; ring

def cell (t : State m J Δ) (D : Fin m → Fin m → ℚ) (g P : ℚ) (u : ℕ) (h i : Fin t.active.card) : ℕ :=
  letI := slotOrder m Δ
  let idx := sortedIndex t
  let sites := (List.finRange t.active.card).map idx
  let tag := fun x : t.active ↦ x.val.1
  let own := sites.filter (fun x ↦ decide (tag x=tag (idx i)))
  let d := D (idx i).val.1
  let flag := ColocatedCost.select u (fun x ↦ d (tag x)) own sites Δ (idx h)
  (materialize g P d tag sites flag.chosen (idx h)).2

theorem cell_cost (t : State m J Δ) (D : Fin m → Fin m → ℚ) (g P : ℚ) (u : ℕ) (h i : Fin t.active.card) :
    cell t D g P u h i ≤ allowance t.active.card := by
  letI := slotOrder m Δ
  let idx := sortedIndex t
  let sites := (List.finRange t.active.card).map idx
  let tag := fun x : t.active ↦ x.val.1
  let own := sites.filter (fun x ↦ decide (tag x=tag (idx i)))
  let d := D (idx i).val.1
  let flag := ColocatedCost.select u (fun x ↦ d (tag x)) own sites Δ (idx h)
  have hlen : sites.length=t.active.card := by simp [sites]
  exact (materialized g P d tag sites flag.chosen (idx h)).2.trans_eq (congrArg allowance hlen)

def work (t : State m J Δ) (D : Fin m → Fin m → ℚ) (g P : ℚ) (u : ℕ) :=
  ∑ i : Fin t.active.card, ∑ h : Fin t.active.card, cell t D g P u h i

def bound (M : ℕ) := M*(M*allowance M)

/-- Column layout, distance reads and visit counts are independent of the
    coefficient values installed in the scalar program. The diagnostic
    counter can use fixed placeholders without recomputing the clock. -/
theorem same_work (t : State m J Δ) (D : Fin m → Fin m → ℚ) (g P a b : ℚ) (u : ℕ) :
    work t D g P u=work t D a b u := by
  unfold work
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro h hh
  simp only [cell,materialize,ColumnLabels.count_independent g P a b]

theorem mono {N M : ℕ} (hm : N ≤ M) : allowance N ≤ allowance M := by
  have hl := PhysicalColumn.length_mono hm
  unfold allowance perCell gaps lists CompiledTaper.knotCount
  dsimp only
  gcongr

theorem tight_total (t : State m J Δ) (D : Fin m → Fin m → ℚ) (g P : ℚ) (u : ℕ) :
    work t D g P u ≤ bound t.active.card := by
  calc
    _ ≤ ∑ _i : Fin t.active.card, ∑ _h : Fin t.active.card, allowance t.active.card :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun h _ ↦ cell_cost _ _ _ _ _ h i
    _ = _ := by simp [bound]

theorem total (t : State m J Δ) (D : Fin m → Fin m → ℚ) (g P : ℚ) (u : ℕ) :
    work t D g P u ≤ bound (m*Δ) := by
  let N := t.active.card
  let M := m*Δ
  have hm : N ≤ M := RunCounts.active_cap t
  calc
    work t D g P u ≤ ∑ _i : Fin N, ∑ _h : Fin N, allowance N := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun h _ ↦ cell_cost _ _ _ _ _ h i
    _ = N*(N*allowance N) := by simp
    _ ≤ _ := Nat.mul_le_mul hm (Nat.mul_le_mul hm (mono hm))

end UFL.CentralColumns
