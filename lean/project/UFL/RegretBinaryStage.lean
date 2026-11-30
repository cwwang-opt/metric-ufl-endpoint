import UFL.RegretBinaryExpr

namespace UFL.RegretBinaryStage
open UFL.Regret UFL.ScoreBits UFL.ScalarProgram UFL.BoundaryMeter UFL.RegretBinaryExpr
variable {m n : ℕ}

def flag (w k : ℕ) (l r : Expr) (hl : Leaves w l) (hr : Leaves w r)
    (hs : size (.node .flag l r) ≤ k) : Work Bool :=
  let z := calcQ w k (.node .flag l r) ⟨hl,hr⟩ hs
  ⟨decide (z.value.num ≠ 0),z.cells+1⟩

theorem flag_spec (w k : ℕ) (l r : Expr) (hl : Leaves w l) (hr : Leaves w r)
    (hs : size (.node .flag l r) ≤ k) :
    (flag w k l r hl hr hs).value=decide (value l ≤ value r) ∧
    (flag w k l r hl hr hs).ticks ≤ RegretBinaryExpr.budget w k+1 := by
  let z := calcQ w k (.node .flag l r) ⟨hl,hr⟩ hs
  change decide (z.value.num≠0)=_ ∧ z.cells+1 ≤ _
  refine ⟨?_,Nat.add_le_add_right z.limited 1⟩
  rw [z.correct]; by_cases h : value l ≤ value r <;> simp [value,gate,h]

def initial (w : ℕ) (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i,Fits (f i) w) (hd : ∀ j i,Fits (d j i) w) (i₀ : Fin m) (j : Fin n) :=
  RegretBinaryExpr.scan w 3 (fun i => .node .add (.input (f i)) (.input (d j i))) (fun _ => ⟨true,0⟩)
    (fun i => ⟨hf i,hd j i⟩) (fun _ => le_rfl) i₀

theorem initial_spec (w : ℕ) (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i,Fits (f i) w) (hd : ∀ j i,Fits (d j i) w) (i₀ : Fin m) (j : Fin n) :
    (initial w f d hf hd i₀ j).value=individual f d i₀ j ∧
      (initial w f d hf hd i₀ j).ticks ≤ scanBudget m w 3 0 := by
  obtain ⟨he,hc⟩ := RegretBinaryExpr.scan_spec w 3
    (fun i => Expr.node .add (.input (f i)) (.input (d j i))) (fun _ => ⟨true,0⟩)
    (fun i => ⟨hf i,hd j i⟩) (fun _ => le_rfl) i₀ 0 (fun _ => le_rfl)
  exact ⟨he.trans (firstScan_spec f d i₀ j).1,hc⟩

structure DataBits (D : Data m n) (w : ℕ) : Prop where
  fee : ∀ i,Fits (D.fee i) w
  dist : ∀ j i,Fits (D.dist j i) w
  valB : Fits D.B w

def rowPrice (D : Data m n) (μ : ℕ) (s : Counts m n) (j : Fin n) (i : Fin m) : Expr :=
  .node .add (.node .mul (.input μ) (.input (D.dist j i))) (.node .mul (.input D.B) (.input (s.weight j i)))

def admission (D : Data m n) (w : ℕ) (HD : DataBits D w) (j : Fin n) (i : Fin m) : Work Bool :=
  flag w 5 (.node .add (.input (D.fee i)) (.input (D.dist j i))) (.input D.B)
    ⟨HD.fee i,HD.dist j i⟩ HD.valB le_rfl

theorem admission_spec (D : Data m n) (w : ℕ) (HD : DataBits D w) (j : Fin n) (i : Fin m) :
    (admission D w HD j i).value=decide (D.fee i+D.dist j i ≤ D.B) ∧
      (admission D w HD j i).ticks ≤ RegretBinaryExpr.budget w 5+1 :=
  flag_spec w 5 (.node .add (.input (D.fee i)) (.input (D.dist j i))) (.input D.B)
    ⟨HD.fee i,HD.dist j i⟩ HD.valB le_rfl

def row (D : Data m n) (μ w : ℕ) (s : Counts m n) (HD : DataBits D w) (hμ : Fits (μ:ℚ) w)
    (hw : ∀ j i,Fits (s.weight j i:ℚ) w) (j : Fin n) : Work (Fin m) :=
  RegretBinaryExpr.scan w 7 (rowPrice D μ s j) (admission D w HD j)
    (fun i => ⟨⟨hμ,HD.dist j i⟩,HD.valB,hw j i⟩) (fun _ => le_rfl) (D.base j)

theorem row_spec (D : Data m n) (μ w : ℕ) (s : Counts m n) (HD : DataBits D w) (hμ : Fits (μ:ℚ) w)
    (hw : ∀ j i,Fits (s.weight j i:ℚ) w) (j : Fin n) :
    (row D μ w s HD hμ hw j).value=(move D μ s).dest j ∧
    (row D μ w s HD hμ hw j).ticks ≤ scanBudget m w 7 (RegretBinaryExpr.budget w 5+1) := by
  obtain ⟨he,hc⟩ := RegretBinaryExpr.scan_spec w 7 (rowPrice D μ s j) (admission D w HD j)
    (fun i => ⟨⟨hμ,HD.dist j i⟩,HD.valB,hw j i⟩) (fun _ => le_rfl) (D.base j) _
    (fun i => (admission_spec D w HD j i).2)
  have ha : (fun i => (admission D w HD j i).value)=
      (fun i => decide (D.fee i+D.dist j i ≤ D.B)) := funext (fun i => (admission_spec D w HD j i).1)
  rw [ha] at he
  exact ⟨he.trans (rowScan_spec D μ s j).1,hc⟩

def colScore (D : Data m n) (μ : ℕ) (s : Counts m n) (i : Fin m) : Expr :=
  .node .sub (.node .mul (.input μ) (.input (D.fee i)))
    (.node .mul (.input D.B) (sumFin (fun j => .input (s.weight j i))))

theorem col_value (D : Data m n) (μ : ℕ) (s : Counts m n) (i : Fin m) :
    value (colScore D μ s i)=sitePrice D μ s i := by
  simp [colScore,value,gate,sum_value,sitePrice]

private theorem col_size (D : Data m n) (μ : ℕ) (s : Counts m n) (i : Fin m) :
    size (.node .flag (colScore D μ s i) (.input 0)) ≤ 2*n+10 := by
  have hh := sum_size (fun j : Fin n => Expr.input (s.weight j i)) 1 (fun _ => le_rfl)
  simp only [colScore,size]; omega

def site (D : Data m n) (μ w : ℕ) (s : Counts m n) (HD : DataBits D w) (hμ : Fits (μ:ℚ) w)
    (hw : ∀ j i,Fits (s.weight j i:ℚ) w) (i : Fin m) : Work ℕ :=
  let a := flag w 3 (.input (D.fee i)) (.input D.B) (HD.fee i) HD.valB le_rfl
  let h : Leaves w (colScore D μ s i) :=
    ⟨⟨hμ,HD.fee i⟩,HD.valB,sum_leaves _ (fun j => hw j i)⟩
  let c := flag w (2*n+10) (colScore D μ s i) (.input 0) h (RatHeight.zero_b _) (col_size D μ s i)
  ⟨if a.value && c.value then 1 else 0,a.ticks+c.ticks⟩

theorem site_spec (D : Data m n) (μ w : ℕ) (s : Counts m n) (HD : DataBits D w) (hμ : Fits (μ:ℚ) w)
    (hw : ∀ j i,Fits (s.weight j i:ℚ) w) (i : Fin m) :
    (site D μ w s HD hμ hw i).value=(move D μ s).y i ∧
    (site D μ w s HD hμ hw i).ticks ≤ (RegretBinaryExpr.budget w 3+1)+(RegretBinaryExpr.budget w (2*n+10)+1) := by
  let h : Leaves w (colScore D μ s i) := ⟨⟨hμ,HD.fee i⟩,HD.valB,sum_leaves _ (fun j => hw j i)⟩
  obtain ⟨ha,wa⟩ := flag_spec w 3 (.input (D.fee i)) (.input D.B) (HD.fee i) HD.valB le_rfl
  obtain ⟨hc,wc⟩ := flag_spec w (2*n+10) (colScore D μ s i) (.input 0) h (RatHeight.zero_b _) (col_size D μ s i)
  exact ⟨by
    by_cases hfee : D.fee i ≤ D.B <;> simp [site,move,ha,hc,col_value,value,hfee],
    Nat.add_le_add wa wc⟩

end UFL.RegretBinaryStage
