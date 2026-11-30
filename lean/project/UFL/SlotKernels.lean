import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! Counted list algorithms realizing the collection primitives used by the
    strict rational loop. The integer counter charges comparisons or cells. -/
namespace UFL.SlotKernels

def probe [DecidableEq α] (x : α) : List α → Bool × ℕ
  | [] => (false,0)
  | y::ys => if x=y then (true,1) else let t := probe x ys; (t.1,t.2+1)

theorem probe_spec [DecidableEq α] (x : α) (xs : List α) :
    (probe x xs).1=decide (x ∈ xs) ∧ (probe x xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [probe]
  | cons y ys ih =>
    by_cases h : x=y <;> simp [probe,h,ih.1] <;> omega

def unique [DecidableEq α] : List α → List α × ℕ
  | [] => ([],0)
  | x::xs => let t := unique xs; let p := probe x t.1
             (if p.1 then t.1 else x::t.1, t.2+p.2+1)

theorem unique_spec [DecidableEq α] (xs : List α) :
    (unique xs).1.toFinset=xs.toFinset ∧ (unique xs).1.Nodup ∧
      (unique xs).1.length≤xs.length ∧ (unique xs).2≤xs.length^2 := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    obtain ⟨he,hn,hl,hc⟩ := ih
    have p := probe_spec x (unique xs).1
    have hcount : (unique xs).2+(probe x (unique xs).1).2+1 ≤ (xs.length+1)^2 := by
      nlinarith only [p.2,hl,hc,Nat.zero_le xs.length]
    by_cases hx : x ∈ (unique xs).1
    · have hv : x ∈ xs.toFinset := he ▸ List.mem_toFinset.mpr hx
      simpa [unique,p.1,hx,he,hn,Finset.insert_eq_of_mem hv] using And.intro (hl.trans (Nat.le_succ _)) hcount
    · simpa [unique,p.1,hx,he,hn] using And.intro hl hcount

def sortedInsert [LinearOrder α] (x : α) : List α → List α × ℕ
  | [] => ([x],0)
  | y::ys => if x≤y then (x::y::ys,1)
             else let t := sortedInsert x ys; (y::t.1,t.2+1)

theorem sorted_insert_spec [LinearOrder α] (x : α) (xs : List α) :
    (sortedInsert x xs).1=xs.orderedInsert (· ≤ ·) x ∧ (sortedInsert x xs).2≤xs.length := by
  induction xs with
  | nil => simp [sortedInsert]
  | cons y ys ih => by_cases h : x≤y <;> simp [sortedInsert,h,ih.1] <;> omega

def sort [LinearOrder α] : List α → List α × ℕ
  | [] => ([],0)
  | x::xs => let t := sort xs; let i := sortedInsert x t.1; (i.1,t.2+i.2)

theorem sort_spec [LinearOrder α] (xs : List α) :
    (sort xs).1=xs.insertionSort (· ≤ ·) ∧ (sort xs).2≤xs.length^2 := by
  induction xs with
  | nil => simp [sort]
  | cons x xs ih =>
    have h := sorted_insert_spec x (sort xs).1
    have hl : (sort xs).1.length = xs.length := by rw [ih.1,List.length_insertionSort]
    constructor
    · simpa only [sort,List.insertionSort_cons,ih.1] using h.1
    · change (sort xs).2 + (sortedInsert x (sort xs).1).2 ≤ (xs.length+1)^2
      nlinarith only [ih.2,h.2,hl,Nat.zero_le xs.length]

theorem represented_sort [LinearOrder α] (A : Finset α) (xs : List α) (h : (xs:Multiset α)=A.val) :
    (sort xs).1=A.sort (· ≤ ·) ∧ (sort xs).2 ≤ A.card^2 := by
  have hn : xs.length=A.card := by simpa using congrArg Multiset.card h
  refine ⟨?_,hn ▸ (sort_spec xs).2⟩
  rw [(sort_spec xs).1,←List.mergeSort_eq_insertionSort]
  change xs.mergeSort (fun a b ↦ decide (a≤b)) = Multiset.sort A.val (· ≤ ·)
  rw [←h,Multiset.coe_sort]

theorem image_rep [DecidableEq β] (f : α → β) (xs : List α) [DecidableEq α] :
    (unique (xs.map f)).1.toFinset=xs.toFinset.image f ∧
      (unique (xs.map f)).2≤xs.length^2 := by
  have h := unique_spec (xs.map f)
  refine ⟨?_,by simpa using h.2.2.2⟩
  rw [h.1]; ext y; simp

theorem union_rep [DecidableEq α] (xs ys : List α) :
    (unique (xs++ys)).1.toFinset=xs.toFinset ∪ ys.toFinset ∧
      (unique (xs++ys)).2≤(xs.length+ys.length)^2 := by
  have h := unique_spec (xs++ys)
  exact ⟨by rw [h.1]; simp,by simpa using h.2.2.2⟩

/-- Lists implement sequential array reads on a multitape model. -/
def fetch (xs : List α) (i : ℕ) : Option α × ℕ :=
  match xs,i with
  | [],_ => (none,0)
  | x::_,0 => (some x,1)
  | _::rest,i+1 => let t := fetch rest i; (t.1,t.2+1)

theorem fetch_spec (xs : List α) (i : ℕ) : (fetch xs i).1=xs[i]? ∧ (fetch xs i).2 ≤ xs.length := by
  induction xs generalizing i with
  | nil => simp [fetch]
  | cons y ys ih =>
    cases i with
    | zero => simp [fetch]
    | succ i => simpa [fetch] using ih i

end UFL.SlotKernels
