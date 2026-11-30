import UFL.RegretBinaryStage
import UFL.RegretBinaryNat

namespace UFL.RegretBinaryRun
open UFL.Regret UFL.RegretBinaryStage UFL.ScoreBits UFL.ScalarProgram UFL.BoundaryMeter UFL.RegretBinaryExpr
variable {m n : ℕ}

def inputWidth (m n b : ℕ) := b+budgetBits n b+charge m n+horizon m n+10
def startCost (m n b : ℕ) := n*scanBudget m b 3 0+RegretBinaryExpr.budget b (1+4*n)

theorem sumCap {k C : ℕ} {f : Fin k → ℕ} (h : ∀ i,f i ≤ C) : (∑ i,f i) ≤ k*C := by
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

private theorem data_ext (D E : Data m n) (hf : D.fee=E.fee) (hd : D.dist=E.dist) (hB : D.B=E.B)
    (ha : D.base=E.base) : D=E := by
  cases D; cases E; simp_all

def start (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (hf : ∀ i,0 ≤ f i) (hd : ∀ j i,0 ≤ d j i)
    (i₀ : Fin m) (b : ℕ) (hfb : ∀ i,Fits (f i) b) (hdb : ∀ j i,Fits (d j i) b) :
    BinaryDecisions.Result (mkData f d hf hd i₀) (startCost m n b) := by
  let rows := Vector.ofFn (initial b f d hfb hdb i₀)
  let a := fun j => (rows.get j).value
  have rowSpec (j) : a j=individual f d i₀ j ∧ (rows.get j).ticks ≤ scanBudget m b 3 0 := by
    simpa [a,rows,Vector.get_eq_getElem] using initial_spec b f d hfb hdb i₀ j
  let e := fun j : Fin n => Expr.node .add (.input (f (a j))) (.input (d j (a j)))
  have leF : Leaves b (sumFin e) := sum_leaves e (fun j => ⟨hfb _,hdb _ _⟩)
  have sizeF : size (sumFin e) ≤ 1+4*n := by simpa [Nat.mul_comm] using sum_size e 3 (fun _ => le_rfl)
  let q := calcQ b (1+4*n) (sumFin e) leF sizeF
  have qeq : q.value=Regret.budget f d a := by simpa only [sum_value,Regret.budget,e,value,gate] using q.correct
  let D : Data m n := ⟨f,d,q.value,a,by
    intro j; rw [qeq]; exact Finset.single_le_sum (fun k _ => add_nonneg (hf _) (hd k _)) (Finset.mem_univ j)⟩
  have ae : a=individual f d i₀ := funext (fun j => (rowSpec j).1)
  refine ⟨D,(∑ j,(rows.get j).ticks)+q.cells,data_ext _ _ rfl rfl ?_ ae,?_⟩
  · change q.value=_; rw [qeq,ae]; rfl
  · exact Nat.add_le_add (sumCap (fun j => (rowSpec j).2)) q.limited

def stageCost (m n w T : ℕ) :=
  n*scanBudget m w 7 (RegretBinaryExpr.budget w 5+1)+
  m*((RegretBinaryExpr.budget w 3+1)+(RegretBinaryExpr.budget w (2*n+10)+1))+
  RegretBinaryNat.updateBound m n (RegretBinaryNat.width T)

def stage (D : Data m n) (μ w T : ℕ) (s : Counts m n) (HD : DataBits D w) (hμ : Fits (μ:ℚ) w)
    (ht : intBits T ≤ w) (hw : ∀ j i,s.weight j i ≤ T) (hx : ∀ j i,s.assigned j i ≤ T)
    (ho : ∀ i,s.opened i ≤ T) : BinaryDecisions.Result (update s (move D μ s)) (stageCost m n w T) := by
  have hw' (j i) : Fits (s.weight j i:ℚ) w := fits_mono (counter_height _ _ (hw j i)) ht
  let rows := Vector.ofFn (row D μ w s HD hμ hw')
  let cols := Vector.ofFn (site D μ w s HD hμ hw')
  let a : Move m n := ⟨fun j => (rows.get j).value,fun i => (cols.get i).value⟩
  have hr (j) : a.dest j=(move D μ s).dest j ∧
      (rows.get j).ticks ≤ scanBudget m w 7 (RegretBinaryExpr.budget w 5+1) := by
    simpa [a,rows,Vector.get_eq_getElem] using row_spec D μ w s HD hμ hw' j
  have hc (i) : a.y i=(move D μ s).y i ∧
      (cols.get i).ticks ≤ (RegretBinaryExpr.budget w 3+1)+(RegretBinaryExpr.budget w (2*n+10)+1) := by
    simpa [a,cols,Vector.get_eq_getElem] using site_spec D μ w s HD hμ hw' i
  let out := RegretBinaryNat.advance (RegretBinaryNat.width T) s a
  have ae : a=move D μ s := by
    have e₁ := funext (fun j => (hr j).1)
    have e₂ := funext (fun i => (hc i).1)
    change Move.mk a.dest a.y=Move.mk (move D μ s).dest (move D μ s).y
    rw [e₁,e₂]
  obtain ⟨he,hz⟩ := RegretBinaryNat.advance_spec T s a hw hx ho (fun i => by rw [(hc i).1]; exact y_le D μ s i)
  refine ⟨out.value,(∑ j,(rows.get j).ticks)+(∑ i,(cols.get i).ticks)+out.ticks,
    he.trans (congrArg (update s) ae),?_⟩
  exact Nat.add_le_add (Nat.add_le_add (sumCap (fun j => (hr j).2)) (sumCap (fun i => (hc i).2))) hz.le

def stageAt (D : Data m n) (μ w T k : ℕ) (s : Counts m n) (hs : s=run D μ k) (hk : k ≤ T)
    (HD : DataBits D w) (hμ : Fits (μ:ℚ) w) (ht : intBits T ≤ w) :
    BinaryDecisions.Result (run D μ (k+1)) (stageCost m n w T) := by
  have inv := count_inv D μ k
  rw [←hs] at inv
  let q := stage D μ w T s HD hμ ht (fun j i => ((inv.1 j i).1).trans hk)
    (fun j i => ((inv.1 j i).2.1).trans hk) (fun i => (inv.2.1 i).trans hk)
  exact ⟨q.value,q.cells,q.correct.trans (by rw [hs]; rfl),q.limited⟩

def loop (D : Data m n) (μ w T : ℕ) (HD : DataBits D w) (hμ : Fits (μ:ℚ) w)
    (ht : intBits T ≤ w) : (left k : ℕ) → k+left=T → (s : Counts m n) → s=run D μ k → ℕ → Work (Counts m n)
  | 0,_,_,s,_,total => ⟨s,total⟩
  | left+1,k,h,s,hs,total =>
    let q := stageAt D μ w T k s hs (by omega) HD hμ ht
    loop D μ w T HD hμ ht left (k+1) (by omega) q.value q.correct (total+q.cells)

theorem loop_spec (D : Data m n) (μ w T : ℕ) (HD : DataBits D w) (hμ : Fits (μ:ℚ) w)
    (ht : intBits T ≤ w) (left k : ℕ) (h : k+left=T) (s : Counts m n) (hs : s=run D μ k) (total : ℕ) :
    let e := loop D μ w T HD hμ ht left k h s hs total
    e.value=run D μ T ∧ e.ticks ≤ total+left*stageCost m n w T := by
  induction left generalizing k s total with
  | zero => simp only [Nat.add_zero] at h; subst k; simpa [loop] using hs
  | succ left ih =>
    let q := stageAt D μ w T k s hs (by omega) HD hμ ht
    obtain ⟨he,hc⟩ := ih (k+1) (by omega) q.value q.correct (total+q.cells)
    refine ⟨he,hc.trans ?_⟩
    have hb := q.limited
    rw [Nat.succ_mul]; omega

end UFL.RegretBinaryRun
