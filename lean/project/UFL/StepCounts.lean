import UFL.RowMoments
import UFL.TaperBits

/-! Count arithmetic operations when evaluating a rational UFL stage. Every
    addition, subtraction and multiplication contributes one unit. A finite
    array model supplies coordinate lookup. Duplicated subexpressions are
    charged each time, so reuse in executable code can only reduce the count. -/

namespace UFL.StepCounts

open DeRand

structure Measured where
  value : Rat
  ops : Nat

def atom (x : Rat) : Measured := ⟨x,0⟩
def add (x y : Measured) : Measured := ⟨x.value+y.value,x.ops+y.ops+1⟩
def sub (x y : Measured) : Measured := ⟨x.value-y.value,x.ops+y.ops+1⟩
def mul (x y : Measured) : Measured := ⟨x.value*y.value,x.ops+y.ops+1⟩

def lin (v : Vector n) : List (Weight n) → Measured
  | [] => atom 0
  | (i,c) :: xs => add (mul (atom c) (atom (v i))) (lin v xs)

theorem lin_spec (v : Vector n) (xs : List (Weight n)) :
    (lin v xs).value = linearValue v xs ∧ (lin v xs).ops = 2*xs.length := by
  induction xs with
  | nil => simp [lin,linearValue,atom]
  | cons w xs ih => cases w; simp [lin,linearValue,add,mul,atom,ih,Nat.mul_add]; omega

def diag (v : Vector n) : List (SiteCoeff n) → Measured
  | [] => atom 0
  | a :: xs =>
    let p := atom (v a.site)
    add (mul (mul (mul (atom a.mass) (atom a.cost)) p) (sub (atom 1) p)) (diag v xs)

theorem diag_spec (v : Vector n) (xs : List (SiteCoeff n)) :
    (diag v xs).value = diagonal v xs ∧ (diag v xs).ops = 5*xs.length := by
  induction xs with
  | nil => simp [diag,diagonal,atom]
  | cons a xs ih => simp [diag,diagonal,mul,sub,add,atom,ih,Nat.mul_add]; omega

def row (v : Vector n) (r : AlignedRow n) : Measured :=
  let y := lin v (r.sites.map SiteCoeff.asMass)
  let V := lin v (r.sites.map SiteCoeff.asCost)
  add (add (add (atom r.backup) (mul (atom r.intercept) V))
    (mul (sub (atom r.tail) (atom r.backup)) y))
    (mul (atom r.slope) (add (mul y V) (diag v r.sites)))

theorem row_spec (v : Vector n) (r : AlignedRow n) :
    (row v r).value = r.score v ∧ (row v r).ops = 13*r.sites.length+9 := by
  have hy := lin_spec v (r.sites.map SiteCoeff.asMass)
  have hV := lin_spec v (r.sites.map SiteCoeff.asCost)
  have hD := diag_spec v r.sites
  simp [row,AlignedRow.score,mul,sub,add,atom,hy,hV,hD]; omega

def rows (v : Vector n) : List (AlignedRow n) → Measured
  | [] => atom 0
  | r :: rs => add (row v r) (rows v rs)

theorem rows_spec (v : Vector n) (rs : List (AlignedRow n)) (M : Nat)
    (hm : ∀ r ∈ rs, r.sites.length ≤ M) : (rows v rs).value = fastRows v rs ∧
      (rows v rs).ops ≤ rs.length*(13*M+10) := by
  induction rs with
  | nil => simp [rows,atom,fastRows]
  | cons r rs ih =>
    have ht := ih (fun u h ↦ hm u (List.mem_cons_of_mem _ h))
    have hr := row_spec v r
    have hsize := hm r (by simp)
    simp [rows,fastRows,add,ht.1,hr,Nat.add_mul]; omega

def stage (fee : Rat) (fees : List (Weight n)) (rs : List (AlignedRow n))
    (v : Vector n) : Measured := add (add (atom fee) (lin v fees)) (rows v rs)

def scoreCost (F J M : Nat) := 2*F+J*(13*M+10)+2

theorem stage_spec (fee : Rat) (fees : List (Weight n)) (rs : List (AlignedRow n))
    (v : Vector n) (M : Nat) (hm : ∀ r ∈ rs, r.sites.length ≤ M) :
    (stage fee fees rs v).value = fastStage fee fees rs v ∧
      (stage fee fees rs v).ops ≤ scoreCost fees.length rs.length M := by
  have hw := lin_spec v fees
  have hr := rows_spec v rs M hm
  simp [stage,fastStage,scoreCost,add,atom,hw,hr.1]; omega

private def measuredBest (a : InputSource n) : List (InputSource n) → InputSource n × Nat
  | [] => (a,0)
  | b :: bs =>
    let keep := if b.value b.survival < a.value a.survival then b else a
    let rest := measuredBest keep bs
    (rest.1,rest.2+2)

theorem best_score_calls (a : InputSource n) (xs : List (InputSource n)) :
    measuredBest a xs = (bestInput a xs,2*xs.length) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => simp [measuredBest,bestInput,ih,Nat.mul_add]

def scoreOps (pivots bits F J M : Nat) := (2*pivots+2*bits)*scoreCost F J M

/-- `pivots` counts candidates after the initial candidate. This bound is for
    arithmetic inside scores; each pair additionally needs a rational comparison. -/
theorem score_ops_uniform (pivots bits F J M : Nat) (hp : pivots ≤ M) (hb : bits ≤ M)
    (hf : F ≤ M) : scoreOps pivots bits F J M ≤ 4*M*scoreCost M J M := by
  unfold scoreOps
  apply Nat.mul_le_mul (by omega)
  unfold scoreCost
  omega

/-- Initial classification reads the input once per knot. Validating all knot
    and slope proposals reads it once per proposal, each compared at most once. -/
def columnVisits (a b delta : Nat) (ds : List Nat) :=
  (knotsCount a b ds)*ds.length + (TaperBits.proposals a b delta ds).length*(ds.length+1)
where knotsCount a b ds := (TaperBits.knots a b ds).length

theorem column_visits_bound (a b delta : Nat) (ds : List Nat) :
    columnVisits a b delta ds ≤ (2*ds.length+1)*(3*ds.length+2) := by
  have h₁ : (TaperBits.knots a b ds).length ≤ 2*ds.length+1 := by
    have : (TaperBits.breaks a b ds).length ≤ 2*ds.length := by
      induction ds with
      | nil => simp [TaperBits.breaks]
      | cons d ds ih => by_cases he : d=0 <;> simp [TaperBits.breaks,he,Nat.mul_add] <;> omega
    simpa [TaperBits.knots] using this
  have h₂ := TaperBits.selection_size a b delta ds
  have hh := Nat.add_le_add (Nat.mul_le_mul_right ds.length h₁)
    (Nat.mul_le_mul_right (ds.length+1) h₂)
  unfold columnVisits columnVisits.knotsCount
  apply Nat.le_trans hh
  grind

end UFL.StepCounts
