import UFL.RunHeights

/-! Attach an operand tree to the exact adaptive objective. Both arguments to
    *every* intermediate operation are bounded even if the final sum cancels. -/
namespace UFL.ScoreOperands
open UFL.DeRand UFL.ScoreBits UFL.RatHeight UFL.StepCounts

inductive Op where | add | sub | mul
inductive Tree where | lit (q : ℚ) | node (op : Op) (a b : Tree)

def eval : Tree → Measured
  | .lit q => atom q
  | .node op a b => match op with
    | .add => add (eval a) (eval b)
    | .sub => sub (eval a) (eval b)
    | .mul => mul (eval a) (eval b)

def Leaves (b : ℕ) : Tree → Prop
  | .lit q => Fits q b
  | .node _ x y => Leaves b x ∧ Leaves b y

def All (h : ℕ) (t : Tree) : Prop :=
  Fits (eval t).value h ∧ match t with
    | .lit _ => True
    | .node _ a b => All h a ∧ All h b

theorem all_mono {k K : ℕ} (h : k ≤ K) (e : Tree) (hu : All k e) : All K e := by
  induction e with
  | lit q => exact ⟨fits_mono hu.1 h,True.intro⟩
  | node op x y hx hy => exact ⟨fits_mono hu.1 h,hx hu.2.1,hy hu.2.2⟩

theorem all_value (e : Tree) {h : ℕ} (hh : All h e) : Fits (eval e).value h := by
  cases e <;> exact hh.1

theorem all_nodes (e : Tree) (b : ℕ) (he : Leaves b e) : All ((2*(eval e).ops+1)*(b+1)) e := by
  induction e with
  | lit q =>
    exact ⟨fits_mono he (by simp [eval,atom]),True.intro⟩
  | node op x y hx hy =>
    let X := eval x; let Y := eval y
    let B := (2*(X.ops+Y.ops+1)+1)*(b+1)
    have hX := hx he.1; have hY := hy he.2
    have h₁ : (2*X.ops+1)*(b+1) ≤ B := Nat.mul_le_mul_right _ (by omega)
    have h₂ : (2*Y.ops+1)*(b+1) ≤ B := Nat.mul_le_mul_right _ (by omega)
    have hSum : (2*X.ops+1)*(b+1)+(2*Y.ops+1)*(b+1)+1 ≤ B := by
      dsimp only [B]; nlinarith only [Nat.zero_le b]
    have vx := all_value x hX; have vy := all_value y hY
    have hx' := all_mono h₁ x hX
    have hy' := all_mono h₂ y hY
    cases op
    all_goals change All B (.node _ x y)
    all_goals apply And.intro _ ⟨hx',hy'⟩
    · exact fits_mono (add_fits vx vy) hSum
    · exact fits_mono (sub_fits vx vy) hSum
    · exact fits_mono (mul_fits vx vy) ((Nat.le_succ _).trans hSum)

def linTree (v : Vector N) : List (Weight N) → Tree
  | [] => .lit 0
  | (i,c)::xs => .node .add (.node .mul (.lit c) (.lit (v i))) (linTree v xs)

def diagTree (v : Vector N) : List (SiteCoeff N) → Tree
  | [] => .lit 0
  | a::xs =>
    let p := Tree.lit (v a.site)
    .node .add (.node .mul (.node .mul (.node .mul (.lit a.mass) (.lit a.cost)) p)
      (.node .sub (.lit 1) p)) (diagTree v xs)

def rowTree (v : Vector N) (r : AlignedRow N) : Tree :=
  let y := linTree v (r.sites.map SiteCoeff.asMass)
  let V := linTree v (r.sites.map SiteCoeff.asCost)
  .node .add (.node .add (.node .add (.lit r.backup) (.node .mul (.lit r.intercept) V))
    (.node .mul (.node .sub (.lit r.tail) (.lit r.backup)) y))
    (.node .mul (.lit r.slope) (.node .add (.node .mul y V) (diagTree v r.sites)))

def rowsTree (v : Vector N) : List (AlignedRow N) → Tree
  | [] => .lit 0
  | r::rs => .node .add (rowTree v r) (rowsTree v rs)

def stageTree (fee : ℚ) (fees : List (Weight N)) (rs : List (AlignedRow N)) (v : Vector N) : Tree :=
  .node .add (.node .add (.lit fee) (linTree v fees)) (rowsTree v rs)

theorem lin_tree_eval (v : Vector N) (xs : List (Weight N)) : eval (linTree v xs)=lin v xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; simp [linTree,lin,eval,ih]

theorem diag_tree_eval (v : Vector N) (xs : List (SiteCoeff N)) : eval (diagTree v xs)=diag v xs := by
  induction xs <;> simp [diagTree,diag,eval, *]

theorem row_tree_eval (v : Vector N) (r : AlignedRow N) : eval (rowTree v r)=row v r := by
  simp [rowTree,row,eval,lin_tree_eval,diag_tree_eval]

theorem rows_tree_eval (v : Vector N) (rs : List (AlignedRow N)) : eval (rowsTree v rs)=rows v rs := by
  induction rs <;> simp [rowsTree,rows,eval,row_tree_eval, *]

theorem stage_tree_eval (fee : ℚ) (fees : List (Weight N)) (rs : List (AlignedRow N)) (v : Vector N) :
    eval (stageTree fee fees rs v)=stage fee fees rs v := by
  simp [stageTree,stage,eval,lin_tree_eval,rows_tree_eval]

theorem lin_leaves (v : Vector N) (xs : List (Weight N)) (b : ℕ) (hv : ∀ i, Fits (v i) b)
    (hw : ∀ w ∈ xs, Fits w.2 b) : Leaves b (linTree v xs) := by
  induction xs with
  | nil => exact zero_b _
  | cons x xs ih =>
    rcases x with ⟨i,c⟩
    exact ⟨⟨hw (i,c) (by simp),hv i⟩,ih (fun w hw' ↦ hw w (by simp [hw']))⟩

theorem diag_leaves (v : Vector N) (xs : List (SiteCoeff N)) (b : ℕ) (hv : ∀ i, Fits (v i) b)
    (hw : SizedSites xs b) : Leaves b (diagTree v xs) := by
  induction xs with
  | nil => exact zero_b _
  | cons x xs ih =>
    have h := hw x (by simp)
    exact ⟨⟨⟨h,hv x.site⟩,one_b _,hv x.site⟩,ih (fun w h' ↦ hw w (by simp [h']))⟩

theorem row_leaves (v : Vector N) (r : AlignedRow N) (M b : ℕ) (hv : ∀ i, Fits (v i) b)
    (hr : SizedRow r M b) : Leaves b (rowTree v r) := by
  obtain ⟨_,hs,hk,hB,hcap,ht⟩ := hr
  have hy := lin_leaves v (r.sites.map SiteCoeff.asMass) b hv (fun w h ↦ by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h; exact (hs a ha).1)
  have hV := lin_leaves v (r.sites.map SiteCoeff.asCost) b hv (fun w h ↦ by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h; exact (hs a ha).2)
  exact ⟨⟨⟨hcap,hk,hV⟩,⟨ht,hcap⟩,hy⟩,hB,⟨hy,hV⟩,diag_leaves v r.sites b hv hs⟩

theorem stage_operands (fee : ℚ) (fees : List (Weight N)) (rs : List (AlignedRow N)) (v : Vector N)
    (M b : ℕ) (hf : Fits fee b) (hw : ∀ w ∈ fees, Fits w.2 b) (hr : ∀ r ∈ rs, SizedRow r M b)
    (hv : ∀ i, Fits (v i) b) :
    All ((2*scoreCost fees.length rs.length M+1)*(b+1)) (stageTree fee fees rs v) := by
  have hrows : Leaves b (rowsTree v rs) := by
    induction rs with
    | nil => exact zero_b _
    | cons r rs ih => exact ⟨row_leaves v r M b hv (hr r (by simp)),ih (fun x hx ↦ hr x (by simp [hx]))⟩
  have hs := (stage_spec fee fees rs v M (fun r h ↦ (hr r h).1)).2
  have hp := all_nodes (stageTree fee fees rs v) b ⟨⟨hf,lin_leaves v fees b hv hw⟩,hrows⟩
  apply all_mono _ _ hp
  rw [stage_tree_eval]
  gcongr

end UFL.ScoreOperands
