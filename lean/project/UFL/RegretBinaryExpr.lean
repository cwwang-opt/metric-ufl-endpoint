import UFL.BinaryFrontScan
import UFL.BinaryDecisions
import UFL.ScalarProgram
import UFL.RegretBudget

namespace UFL.RegretBinaryExpr
open UFL.ScalarProgram UFL.ScoreBits UFL.BoundaryMeter

def sumList : List Expr → Expr
  | [] => .input 0
  | x::xs => .node .add x (sumList xs)

theorem sumList_value (xs : List Expr) : value (sumList xs)=(xs.map value).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumList,value,gate,ih]

theorem sumList_size (xs : List Expr) (K : ℕ) (h : ∀ e∈xs,size e ≤ K) :
    size (sumList xs) ≤ 1+xs.length*(K+1) := by
  induction xs with
  | nil => simp [sumList,size]
  | cons x xs ih =>
    have hh := h x (by simp)
    have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [sumList,size,List.length_cons,Nat.succ_mul]; omega

def sumFin {n : ℕ} (f : Fin n → Expr) := sumList (List.ofFn f)

theorem sum_value {n : ℕ} (f : Fin n → Expr) : value (sumFin f)=∑ j,value (f j) := by
  simp [sumFin,sumList_value,List.map_ofFn,List.sum_ofFn]

theorem sum_size {n : ℕ} (f : Fin n → Expr) (K : ℕ) (h : ∀ j,size (f j) ≤ K) :
    size (sumFin f) ≤ 1+n*(K+1) := by
  have hh (e) (he : e ∈ List.ofFn f) : size e ≤ K := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he; exact h i
  simpa only [sumFin,List.length_ofFn] using sumList_size (List.ofFn f) K hh

theorem sumList_leaves {b : ℕ} (xs : List Expr) (h : ∀ e∈xs,Leaves b e) : Leaves b (sumList xs) := by
  induction xs with
  | nil => exact RatHeight.zero_b _
  | cons x xs ih => exact ⟨h x (by simp),ih (fun e he => h e (List.mem_cons_of_mem _ he))⟩

theorem sum_leaves {b n : ℕ} (f : Fin n → Expr) (h : ∀ j,Leaves b (f j)) : Leaves b (sumFin f) := by
  apply sumList_leaves
  intro e he; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he; exact h i

def budget (b k : ℕ) := k*perGate (k*(b+1))

def calcQ (b k : ℕ) (e : Expr) (h : Leaves b e) (hs : size e ≤ k) :
    BinaryDecisions.Result (value e) (budget b k) :=
  let ht := Nat.mul_le_mul_right (b+1) hs
  let a := execute b (k*(b+1)) e h ht
  ⟨a.value,a.cells,a.correct,(execute_cost _ _ _ _ _).trans (Nat.mul_le_mul_right _ hs)⟩

def scan (b k : ℕ) {m : ℕ} (scores : Fin m → Expr) (ok : Fin m → Work Bool)
    (hs : ∀ i,Leaves b (scores i)) (hlen : ∀ i,size (scores i) ≤ k) (base : Fin m) : Work (Fin m) :=
  let H := k*(b+1)
  let costs := Vector.ofFn (fun i => let r := calcQ b k (scores i) (hs i) (hlen i); (⟨r.value,r.cells⟩ : Work ℚ))
  let get := fun i : Fin m => costs.get i
  have eqv (i) : (get i).value=value (scores i) := by
    simpa [get,costs,Vector.get_eq_getElem] using (calcQ b k (scores i) (hs i) (hlen i)).correct
  have fit (i) : Fits (get i).value H := (eqv i).symm ▸
    fits_mono (bounded (scores i) b (hs i)) (Nat.mul_le_mul_right (b+1) (hlen i))
  let tests := Vector.ofFn ok
  let less := fun i j : Fin m => BinaryFrontScan.pair H (get i).value (get j).value i.val j.val (fit i) (fit j)
  let out := BinaryFrontScan.scan (fun i => ⟨(tests.get i).value,0⟩) less (List.finRange m) base
  ⟨out.value,out.ticks+(∑ i,(get i).ticks)+∑ i,(tests.get i).ticks⟩

def scanBudget (m b k admitCost : ℕ) :=
  m*(RationalWork.allowance (k*(b+1)+1)+1)+m*budget b k+m*admitCost

theorem scan_spec (b k : ℕ) {m : ℕ} (scores : Fin m → Expr) (ok : Fin m → Work Bool)
    (hs : ∀ i,Leaves b (scores i)) (hlen : ∀ i,size (scores i) ≤ k) (base : Fin m)
    (bound : ℕ) (hok : ∀ i,(ok i).ticks ≤ bound) :
    (scan b k scores ok hs hlen base).value=
      (Regret.minScan (fun i => value (scores i)) (fun i => (ok i).value) base).1 ∧
    (scan b k scores ok hs hlen base).ticks ≤ scanBudget m b k bound := by
  let H := k*(b+1)
  let costs := Vector.ofFn (fun i => let r := calcQ b k (scores i) (hs i) (hlen i); (⟨r.value,r.cells⟩ : Work ℚ))
  let get := fun i : Fin m => costs.get i
  let tests := Vector.ofFn ok
  have eqv (i) : (get i).value=value (scores i) := by
    simpa [get,costs,Vector.get_eq_getElem] using (calcQ b k (scores i) (hs i) (hlen i)).correct
  have fit (i) : Fits (get i).value H := (eqv i).symm ▸
    fits_mono (bounded (scores i) b (hs i)) (Nat.mul_le_mul_right (b+1) (hlen i))
  let less := fun i j : Fin m => BinaryFrontScan.pair H (get i).value (get j).value i.val j.val (fit i) (fit j)
  let admit := fun i : Fin m => (⟨(tests.get i).value,0⟩ : Work Bool)
  let rank := ExecSelect.key (fun i => value (scores i)) Fin.val
  let out := BinaryFrontScan.scan admit less (List.finRange m) base
  have hl (i j : Fin m) : (less i j).value=decide (rank i < rank j) ∧
      (less i j).ticks ≤ RationalWork.allowance (H+1)+1 := by
    obtain ⟨he,hh⟩ := BinaryFrontScan.pair_spec H (get i).value (get j).value i.val j.val (fit i) (fit j)
    refine ⟨he.trans ?_,hh⟩
    simp only [rank,ExecSelect.key,eqv i,eqv j]
  have ha (i : Fin m) : (admit i).value=(ok i).value ∧ (admit i).ticks ≤ 0 := by
    simp [admit,tests,Vector.get_eq_getElem]
  obtain ⟨he,hc⟩ := BinaryFrontScan.scan_spec rank _ admit less 0 _ ha hl (List.finRange m) base
  have hp : (∑ i,(get i).ticks) ≤ m*budget b k := by
    simpa [get,costs,Vector.get_eq_getElem] using Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => (calcQ b k (scores i) (hs i) (hlen i)).limited)
  have hw : (∑ i,(tests.get i).ticks) ≤ m*bound := by
    simpa [tests,Vector.get_eq_getElem] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hok i)
  change out.ticks ≤ _ at hc
  simp only [List.length_finRange,zero_add] at hc
  exact ⟨he,Nat.add_le_add (Nat.add_le_add hc hp) hw⟩

end UFL.RegretBinaryExpr
