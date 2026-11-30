import UFL.RegretScan
import UFL.RegretFinish

/-! Array-register implementation with charges for finite scans. One unit of
scan work is an admission test or one comparison of lexicographic keys.
The multiplier covers the table reads and scalar operations producing both keys. -/
namespace UFL.Regret
open Finset
variable {m n : ℕ}

theorem firstScan_spec (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (i₀ : Fin m) (j : Fin n) :
    (firstScan f d i₀ j).1 = individual f d i₀ j ∧ (firstScan f d i₀ j).2 ≤ 2*m := by
  simpa [firstScan,individual] using minScan_spec (fun i => f i+d j i)
    (fun _ => true) i₀ rfl univ (by simp)

def prepBudget (m n : ℕ) := n*(48*m+8)+4
def stageBudget (m n : ℕ) := n*(48*m+12) + m*(8*n+20) + n*(m*24) + 4*m + 8
def finishBudget (m n : ℕ) := (m*(4*n+4)+6*(n*m)+3*n+4) +
  (m*(8*n+8)+6*(n*m)+4) + 2*(6*m+n*(6*m+4)+4*n+4) + 1
def workBudget (m n : ℕ) := prepBudget m n + horizon m n*stageBudget m n + finishBudget m n

def prepareMeter (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ j i, 0 ≤ d j i) (i₀ : Fin m) : Data m n × ℕ :=
  let rows := cache (firstScan f d i₀)
  let b := cache (fun j => (rows j).1)
  let w : Data m n := ⟨f,d,budget f d b,b,fun j =>
    single_le_sum (fun k _ => add_nonneg (hf (b k)) (hd k (b k))) (mem_univ j)⟩
  (w,(∑ j, (24*(rows j).2+8)) + 4)

theorem prepareMeter_spec (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ j i, 0 ≤ d j i) (i₀ : Fin m) :
    (prepareMeter f d hf hd i₀).1 = mkData f d hf hd i₀ ∧
    (prepareMeter f d hf hd i₀).2 ≤ prepBudget m n := by
  have hb : cache (fun j => ((cache (firstScan f d i₀)) j).1) = individual f d i₀ := by
    funext j; simpa using (firstScan_spec f d i₀ j).1
  refine ⟨by simp only [prepareMeter,hb,mkData],?_⟩
  have hh := sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ =>
    Nat.add_le_add_right (Nat.mul_le_mul_left 24 (firstScan_spec f d i₀ j).2) 8)
  simp only [prepareMeter,cache_apply,prepBudget]
  simpa [show 24*(2*m)=48*m by ring] using Nat.add_le_add_right hh 4

def siteMeter (D : Data m n) (μ : ℕ) (s : Counts m n) (i : Fin m) : ℕ × ℕ :=
  let total := tally (List.ofFn (fun j => (s.weight j i : ℚ)))
  (if D.fee i ≤ D.B ∧ μ*D.fee i-D.B*total.1 ≤ 0 then 1 else 0,8*total.2+20)

theorem siteMeter_spec (D : Data m n) (μ : ℕ) (s : Counts m n) (i : Fin m) :
    siteMeter D μ s i = ((move D μ s).y i,8*n+20) := by
  simp [siteMeter,move,sitePrice,tally_spec,List.sum_ofFn]

@[noinline] def countView (w x : Vector (Vector ℕ m) n) (y : Fin m → ℕ) : Counts m n :=
  ⟨fun j i => (w.get j).get i,fun j i => (x.get j).get i,y⟩

/-- This barrier receives fully materialized cells before projecting their three fields. -/
@[noinline] def projectCells (cells : Vector (Vector (ℕ × ℕ × ℕ) m) n)
    (cols : Fin m → ℕ × ℕ) : Counts m n × ℕ :=
  (countView (matrixStore (fun j i => ((cells.get j).get i).1))
    (matrixStore (fun j i => ((cells.get j).get i).2.1)) (cache (fun i => (cols i).1)),
    (∑ j, ∑ i, ((cells.get j).get i).2.2) + ∑ i, (cols i).2)

def meterUpdate (s : Counts m n) (a : Move m n) : Counts m n × ℕ :=
  projectCells (matrixStore (fun j i =>
    let x := bit a.dest j i
    ((s.weight j i+x-a.y i,s.assigned j i+x,24) : ℕ × ℕ × ℕ)))
    (cache (fun i => ((s.opened i+a.y i,4) : ℕ × ℕ)))

theorem counts_ext (a b : Counts m n) (hw : ∀ j i, a.weight j i = b.weight j i)
    (hx : ∀ j i, a.assigned j i = b.assigned j i) (hy : ∀ i, a.opened i = b.opened i) : a=b := by
  cases a with
  | mk w x y =>
    cases b with
    | mk w' x' y' =>
      have h₁ : w=w' := funext (fun j => funext (hw j))
      have h₂ : x=x' := funext (fun j => funext (hx j))
      have h₃ : y=y' := funext hy
      cases h₁; cases h₂; cases h₃; rfl

theorem meterUpdate_spec (s : Counts m n) (a : Move m n) :
    meterUpdate s a = (update s a,n*(m*24)+4*m) := by
  refine Prod.ext ?_ ?_
  · apply counts_ext <;> intros <;> simp [meterUpdate,projectCells,countView,update]
  · simp [meterUpdate,projectCells,Nat.mul_comm 4]

def meterStep (D : Data m n) (μ : ℕ) (s : Counts m n) : Counts m n × ℕ :=
  let rows := cache (rowScan D μ s)
  let cols := cache (siteMeter D μ s)
  let v : Move m n := ⟨cache (fun j => (rows j).1),cache (fun i => (cols i).1)⟩
  let r := meterUpdate s v
  (r.1,(∑ j, (24*(rows j).2+12)) + (∑ i, (cols i).2) + r.2 + 8)

theorem meterStep_spec (D : Data m n) (μ : ℕ) (s : Counts m n) :
    (meterStep D μ s).1 = update s (move D μ s) ∧ (meterStep D μ s).2 ≤ stageBudget m n := by
  have hb : cache (fun j => ((cache (rowScan D μ s)) j).1) = (move D μ s).dest := by
    funext j; simpa using (rowScan_spec D μ s j).1
  have hy : cache (fun i => ((cache (siteMeter D μ s)) i).1) = (move D μ s).y := by
    funext i; simp [siteMeter_spec]
  refine ⟨by simp only [meterStep,hb,hy,meterUpdate_spec],?_⟩
  have hh := sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ =>
    Nat.add_le_add_right (Nat.mul_le_mul_left 24 (rowScan_spec D μ s j).2) 12)
  have hk : (∑ j, (24*(rowScan D μ s j).2+12)) ≤ n*(48*m+12) := by
    simpa [show 24*(2*m)=48*m by ring] using hh
  simp only [meterStep,cache_apply,meterUpdate_spec,siteMeter_spec,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,stageBudget]
  omega

def meterLoop (D : Data m n) (μ : ℕ) : ℕ → Counts m n → ℕ → Counts m n × ℕ
  | 0,s,k => (s,k)
  | t+1,s,k =>
    let r := meterStep D μ s
    meterLoop D μ t r.1 (k+r.2)

theorem meterLoop_spec (D : Data m n) (μ t : ℕ) (s : Counts m n) (k : ℕ) :
    (meterLoop D μ t s k).1 = loop D μ t s ∧
    (meterLoop D μ t s k).2 ≤ k+t*stageBudget m n := by
  induction t generalizing s k with
  | zero => simp [meterLoop,loop]
  | succ t ih =>
    let r := meterStep D μ s
    obtain ⟨h₁,h₂⟩ := ih r.1 (k+r.2)
    obtain ⟨hv,hw⟩ := meterStep_spec D μ s
    change r.1 = _ at hv
    change r.2 ≤ _ at hw
    simp only [meterLoop,loop,Nat.succ_mul]
    refine ⟨h₁.trans (congrArg (loop D μ t) hv),?_⟩
    change (meterLoop D μ t r.1 (k+r.2)).2 ≤ k+(t*stageBudget m n+stageBudget m n)
    omega

/-- Explicit scan execution for the same comparator. Materialization makes every
subsequent output lookup an array read. Final charges follow the actual membership
search, column maxima and the two objective evaluations. -/
def measuredSolve (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ j i, 0 ≤ d j i) (i₀ : Fin m) : Fraction m n × ℕ :=
  let p := prepareMeter f d hf hd i₀
  let D := p.1
  let z := baseTable D.base
  if 0 < D.B then
    let s := meterLoop D (charge m n) (horizon m n) zero p.2
    let v := extractMeter s.1 (horizon m n)
    let cv := evalMeter f d v.1
    let cz := evalMeter f d z.1
    (if cv.1 ≤ cz.1 then v.1 else z.1,s.2+z.2+v.2+cv.2+cz.2+1)
  else (z.1,p.2+z.2)

theorem measuredSolve_spec (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ j i, 0 ≤ d j i) (i₀ : Fin m) :
    (measuredSolve f d hf hd i₀).1 = solve f d hf hd i₀ ∧
    (measuredSolve f d hf hd i₀).2 ≤ workBudget m n := by
  let p := prepareMeter f d hf hd i₀
  let D := mkData f d hf hd i₀
  obtain ⟨h₁,h₂⟩ := prepareMeter_spec f d hf hd i₀
  obtain ⟨hv,hw⟩ := meterLoop_spec D (charge m n) (horizon m n) zero p.2
  have hs : loop D (charge m n) (horizon m n) zero = run D (charge m n) (horizon m n) := by
    rw [run_eq_runTR]; rfl
  have hb := baseTable_spec D.base
  have hx := extractMeter_spec (meterLoop D (charge m n) (horizon m n) zero p.2).1 (horizon m n)
  simp only [measuredSolve,solve,h₁,evalMeter_spec]
  by_cases h : 0 < D.B
  · simp only [show 0 < (mkData f d hf hd i₀).B from h,ite_true]
    constructor
    · rw [show (baseTable (mkData f d hf hd i₀).base).1 = _ from hb.1]
      rw [show (extractMeter (meterLoop D _ _ zero p.2).1 (horizon m n)).1 = _ from hx.1]
      rw [show (meterLoop D (charge m n) (horizon m n) zero p.2).1 = run D _ _ from hv.trans hs]
      rfl
    · change _ ≤ prepBudget m n+horizon m n*stageBudget m n+finishBudget m n
      change p.2 ≤ prepBudget m n at h₂
      unfold finishBudget
      have hz := hb.2
      have he := hx.2
      change (meterLoop D _ _ zero p.2).2+
        (baseTable D.base).2+(extractMeter (meterLoop D _ _ zero p.2).1 _).2+
        (6*m+n*(6*m+4)+4*n+4)+(6*m+n*(6*m+4)+4*n+4)+1 ≤ _
      omega
  · simp only [show ¬0 < (mkData f d hf hd i₀).B from h,ite_false]
    refine ⟨hb.1,?_⟩
    change p.2 ≤ prepBudget m n at h₂
    change p.2+(baseTable D.base).2 ≤ _
    unfold workBudget finishBudget
    have hz := hb.2
    omega

def arraySolve (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ j i, 0 ≤ d j i) (i₀ : Fin m) : Fraction m n :=
  (measuredSolve f d hf hd i₀).1

theorem arraySolve_eq (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ j i, 0 ≤ d j i) (i₀ : Fin m) :
    arraySolve f d hf hd i₀ = solve f d hf hd i₀ :=
  (measuredSolve_spec f d hf hd i₀).1

/-- Modules importing this certificate compile the public comparator entry point
using the explicit array and finite-scan implementation. -/
@[csimp] theorem solve_eq_arraySolve : @solve = @arraySolve := by
  funext m n f d hf hd i₀
  exact (arraySolve_eq f d hf hd i₀).symm

#print axioms solve_eq_arraySolve

end UFL.Regret
