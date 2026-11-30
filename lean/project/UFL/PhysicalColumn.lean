import UFL.CompiledColumn
import UFL.BinaryRounding

/-! A realized binary cell of the physical, sorted taper matrix. -/
namespace UFL.PhysicalColumn
open UFL.RunCache UFL.RationalRun UFL.ScoreBits UFL.CompiledColumn Finset

def binaryBudget (M u : ℕ) := M*(2*RationalWork.allowance (u+1))+lengthBound M*ScalarProgram.perGate (lengthBound M*(u+1))
def visitBudget (M : ℕ) := M*(M+1)+M^2+3*M+1

theorem length_mono {N M : ℕ} (h : N ≤ M) : lengthBound N ≤ lengthBound M := by
  unfold lengthBound CompiledTaper.lengthBound CompiledTaper.knotCount CompiledTaper.testedWidth
    CompiledTaper.massWidth CompiledTaper.trialWidth CompiledTaper.rootWidth CompiledTaper.knotWidth; gcongr

theorem per_gate_mono {N M : ℕ} (h : N ≤ M) : ScalarProgram.perGate N ≤ ScalarProgram.perGate M := by
  have ha := BinaryRounding.allowance_mono (Nat.add_le_add_right h 1)
  have hb := BinaryRounding.allowance_mono (Nat.add_le_add_right h 2)
  unfold ScalarProgram.perGate; omega

theorem budget_mono {N M : ℕ} (u : ℕ) (h : N ≤ M) : binaryBudget N u ≤ binaryBudget M u := by
  have hl := length_mono h
  have hp := per_gate_mono (Nat.mul_le_mul_right (u+1) hl)
  unfold binaryBudget; gcongr

structure Entry (q : ℚ) (M u : ℕ) where
  value : ℚ
  binary : ℕ
  visits : ℕ
  same : value=q
  binary_le : binary ≤ binaryBudget M u
  visits_le : visits ≤ visitBudget M

def cell (t : State m J Δ) (D : Fin m → Fin m → ℚ) (g P : ℚ) (u : ℕ) (hg : Fits g u)
    (hP : Fits P u) (hD : ∀ a b, Fits (D a b) u) (hu : 1 ≤ u) (h i : Fin t.active.card) :
    Entry (cachedQ t D g P h i) (m*Δ) u :=
  letI := slotOrder m Δ
  let idx := sortedIndex t
  let sites := (List.finRange t.active.card).map idx
  let own := sites.filter (fun x ↦ decide (x.val.1=(idx i).val.1))
  let d := fun x : t.active ↦ D (idx i).val.1 x.val.1
  have hn : sites.Nodup := by
    change ((List.finRange t.active.card).map (sortedIndex t)).Nodup
    rw [sorted_index_eq]; exact (List.nodup_finRange _).map (enumerate t).injective
  have hsites (x : t.active) : x ∈ sites := by
    change x ∈ (List.finRange t.active.card).map (sortedIndex t); rw [sorted_index_eq]; exact enum_mem t x
  have hl : sites.length=t.active.card := by simp [sites]
  have hm : own.length ≤ sites.length := List.length_filter_le _ _
  let out := CompiledColumn.run u g P d own sites Δ (idx h) hu hg hP (fun j ↦ hD _ _)
  let spec := CompiledColumn.execution u g P d own sites Δ (idx h) hn (hn.filter _) hsites hu hg hP (fun j ↦ hD _ _)
  have hs : out.marginal=cachedQ t D g P h i := by
    calc
      _ = _ := spec.1
      _ = (TaperScan.radiusAndColumn g P d (group t (idx i)) Δ sites).2 (idx h) := by
        apply congrArg (fun S : Finset t.active ↦ (TaperScan.radiusAndColumn g P d S Δ sites).2 (idx h))
        ext x; simp [own,group,hsites]
      _ = _ := by simp [cachedQ,table_eq,sites,idx,d]
  have hcap : sites.length ≤ m*Δ := hl.trans_le (RunCounts.active_cap t)
  have hb : out.binary ≤ binaryBudget (m*Δ) u := spec.2.1.trans (budget_mono u hcap)
  have hv : out.visits ≤ visitBudget (m*Δ) := spec.2.2.trans (by
    have ho := hm.trans hcap; unfold visitBudget; nlinarith only [Nat.mul_le_mul hcap (Nat.add_le_add_right ho 1),
      Nat.pow_le_pow_left hcap 2,hcap,ho])
  ⟨out.marginal,out.binary,out.visits,hs,hb,hv⟩

end UFL.PhysicalColumn
