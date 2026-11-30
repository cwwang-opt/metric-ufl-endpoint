import UFL.BoundaryRanks
import Init.Data.List.Sort.Impl

namespace UFL.BoundarySortWork

variable {α : Type*}
open List.MergeSort.Internal

/-- The state and branch conditions of the native tail-recursive merge. -/
def mergeMeter (order : α → α → Bool) : List α → List α → List α → List α × ℕ
  | [], ys, acc => (List.reverseAux acc ys,0)
  | xs, [], acc => (List.reverseAux acc xs,0)
  | x::xs, y::ys, acc =>
    let t := if order x y then mergeMeter order xs (y::ys) (x::acc)
             else mergeMeter order (x::xs) ys (y::acc)
    (t.1,t.2+1)

theorem merge_spec (order : α → α → Bool) (xs ys acc : List α) :
    (mergeMeter order xs ys acc).1=acc.reverse ++ List.merge xs ys order ∧
    (mergeMeter order xs ys acc).2 ≤ xs.length+ys.length := by
  induction xs generalizing ys acc with
  | nil => simp [mergeMeter]
  | cons x xs ix =>
    induction ys generalizing acc with
    | nil => simp [mergeMeter]
    | cons y ys iy =>
      cases h:order x y
      · obtain ⟨he,hw⟩ := iy (y::acc)
        simp only [mergeMeter,List.merge,h,Bool.false_eq_true,ite_false,he,List.length_cons,
          List.reverse_cons,List.append_assoc,List.singleton_append,true_and]
        simp only [List.length_cons] at hw
        omega
      · obtain ⟨he,hw⟩ := ix (y::ys) (x::acc)
        simp only [mergeMeter,List.merge,h,ite_true,he,List.length_cons,
          List.reverse_cons,List.append_assoc,List.singleton_append,true_and]
        simp only [List.length_cons] at hw
        omega

/-- The compiler's public native merge produces the same output. -/
theorem native_merge_spec (order : α → α → Bool) (xs ys : List α) :
    (mergeMeter order xs ys []).1=mergeTR xs ys order ∧
    (mergeMeter order xs ys []).2 ≤ xs.length+ys.length := by
  simpa only [List.reverse_nil,List.nil_append,merge_eq_mergeTR] using merge_spec order xs ys []

/-- An execution that charges every comparison of the merge-sort recurrence.
Its return list is the list actually requested by the finite-set ordering. -/
def sortMeter (order : α → α → Bool) : (xs : List α) → List α × ℕ
  | [] => ([],0)
  | [x] => ([x],0)
  | x::y::xs =>
    let lr := splitInTwo ⟨x::y::xs,rfl⟩
    have _h₁ := lr.1.2
    have _h₂ := lr.2.2
    let a := sortMeter order lr.1.1
    let b := sortMeter order lr.2.1
    let c := mergeMeter order a.1 b.1 []
    (c.1,a.2+b.2+c.2)
termination_by xs => xs.length
decreasing_by all_goals simp at * <;> omega

theorem sort_spec (order : α → α → Bool) (xs : List α) :
    (sortMeter order xs).1=xs.mergeSort order ∧ (sortMeter order xs).2 ≤ xs.length^2 := by
  induction xs using (measure (fun l : List α => l.length)).wf.induction with
  | h l ih =>
    match l with
    | [] => simp [sortMeter]
    | [a] => simp [sortMeter]
    | x::y::zs =>
      let k := (x::y::zs).length
      let lr := splitInTwo ⟨x::y::zs,rfl⟩
      let a := sortMeter order lr.1.1
      let b := sortMeter order lr.2.1
      have h₁ : lr.1.1.length=(k+1)/2 := lr.1.2
      have h₂ : lr.2.1.length=k/2 := lr.2.2
      have hk : 2 ≤ k := by simp [k]
      obtain ⟨ha,wa⟩ := ih lr.1.1 (show lr.1.1.length < k by omega)
      obtain ⟨hb,wb⟩ := ih lr.2.1 (show lr.2.1.length < k by omega)
      change a.1=_ at ha
      change b.1=_ at hb
      change a.2 ≤ lr.1.1.length^2 at wa
      change b.2 ≤ lr.2.1.length^2 at wb
      obtain ⟨hm,wm⟩ := merge_spec order a.1 b.1 []
      have mergeEq : (mergeMeter order a.1 b.1 []).1=List.merge a.1 b.1 order := by simpa using hm
      rw [sortMeter,List.mergeSort]
      change (mergeMeter order a.1 b.1 []).1 = List.merge _ _ order ∧
        a.2+b.2+(mergeMeter order a.1 b.1 []).2 ≤ k^2
      refine ⟨by rw [mergeEq,ha,hb],?_⟩
      have alen : a.1.length=lr.1.1.length := by rw [ha,List.length_mergeSort]
      have blen : b.1.length=lr.2.1.length := by rw [hb,List.length_mergeSort]
      rw [alen,blen] at wm
      let p := lr.1.1.length
      let q := lr.2.1.length
      have hp : 1 ≤ p := by dsimp [p]; omega
      have hq : 1 ≤ q := by dsimp [q]; omega
      have sum : p+q=k := by dsimp [p,q]; omega
      have pq : p ≤ p*q := by simpa using Nat.mul_le_mul_left p hq
      have qp : q ≤ p*q := by simpa using Nat.mul_le_mul_right q hp
      change a.2 ≤ p^2 at wa
      change b.2 ≤ q^2 at wb
      change (mergeMeter order a.1 b.1 []).2 ≤ p+q at wm
      rw [←sum]
      nlinarith

/-- Any list representation of the actual finite set yields the same sorted
enumeration that the rank routine requests. The cost bound depends on its cardinality. -/
theorem finite_spec [LinearOrder α] (A : Finset α) (xs : List α) (hx : (xs:Multiset α)=A.val) :
    (sortMeter (fun a b : α => decide (a ≤ b)) xs).1=A.sort (· ≤ ·) ∧
    (sortMeter (fun a b : α => decide (a ≤ b)) xs).2 ≤ A.card^2 := by
  obtain ⟨h,hc⟩ := sort_spec (fun a b : α => decide (a ≤ b)) xs
  have he : A.sort (· ≤ ·)=xs.mergeSort (fun a b => decide (a ≤ b)) := by
    change Multiset.sort A.val (· ≤ ·)=_
    rw [←hx]; rfl
  have hl : xs.length=A.card := by simpa using congrArg Multiset.card hx
  exact ⟨h.trans he.symm,hl ▸ hc⟩

theorem rank_items_spec (index : α → ℕ) (hi : Function.Injective index)
    (A : Finset α) (xs : List α) (hx : (xs:Multiset α)=A.val) :
    (sortMeter (fun a b => decide (index a ≤ index b)) xs).1=BoundaryRanks.items index hi A ∧
    (sortMeter (fun a b => decide (index a ≤ index b)) xs).2 ≤ A.card^2 := by
  letI : LinearOrder α := LinearOrder.lift' index hi
  exact finite_spec A xs hx

#print axioms rank_items_spec

end UFL.BoundarySortWork
