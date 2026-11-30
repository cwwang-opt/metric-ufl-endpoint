import UFL.BoundaryPrepare
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma

namespace UFL.FrontListGrid
open UFL.BoundaryMeter Finset
variable {m D : ℕ}
abbrev Slot (m D : ℕ) := Fin m × Fin D

def emit (z : Fin m → ℕ) (i : Fin m) (suffix : List (Slot m D)) : List (Fin D) → Work (List (Slot m D))
  | [] => ⟨suffix,0⟩
  | a::as =>
    let q := emit z i suffix as
    ⟨if a.val < z i then (i,a)::q.value else q.value,q.ticks+5⟩

theorem emit_spec (z : Fin m → ℕ) (i : Fin m) (suffix : List (Slot m D)) (cs : List (Fin D)) :
    (emit z i suffix cs).value=((cs.map (Prod.mk i)).filter (fun a => decide (a.2.val < z a.1)))++suffix ∧
    (emit z i suffix cs).ticks=cs.length*5 := by
  induction cs with
  | nil => simp [emit]
  | cons a cs ih => by_cases h : a.val < z i <;> simp [emit,h,ih.1,ih.2,Nat.succ_mul]

def rows (z : Fin m → ℕ) (cs : List (Fin D)) : List (Fin m) → Work (List (Slot m D))
  | [] => ⟨[],0⟩
  | i::fs =>
    let tail := rows z cs fs
    let a := emit z i tail.value cs
    ⟨a.value,a.ticks+tail.ticks+1⟩

theorem rows_spec (z : Fin m → ℕ) (cs : List (Fin D)) (fs : List (Fin m)) :
    (rows z cs fs).value=(fs ×ˢ cs).filter (fun a => decide (a.2.val < z a.1)) ∧
    (rows z cs fs).ticks=fs.length*(cs.length*5+1) := by
  induction fs with
  | nil => simp [rows]
  | cons i fs ih =>
    obtain ⟨he,hc⟩ := emit_spec z i (rows z cs fs).value cs
    constructor
    · change (emit z i (rows z cs fs).value cs).value=_
      rw [he,List.product_cons,List.filter_append,ih.1]
    · change (emit z i (rows z cs fs).value cs).ticks+(rows z cs fs).ticks+1=_
      rw [hc,ih.2,List.length_cons,Nat.succ_mul]; omega

def charge (m D : ℕ) := m*(D*5+1)+m+D

def active (z : Fin m → ℕ) : Work (List (Slot m D)) :=
  let v := rows z (List.finRange D) (List.finRange m)
  ⟨v.value,v.ticks+m+D⟩

theorem active_spec (z : Fin m → ℕ) (hz : ∀ i,z i ≤ D) :
    (active (D:=D) z).value.Nodup ∧
    (∀ a,a∈(active (D:=D) z).value ↔ a∈BundleGrid.active z hz) ∧
    (active (D:=D) z).ticks=charge m D := by
  obtain ⟨he,hc⟩ := rows_spec z (List.finRange D) (List.finRange m)
  have eqList : (active (D:=D) z).value=_ := he
  refine ⟨eqList ▸ (((List.nodup_finRange m).product (List.nodup_finRange D)).filter _),?_,?_⟩
  · intro a
    rw [eqList]
    rcases a with ⟨i,k⟩
    simp only [List.mem_filter,List.mem_product,List.mem_finRange,true_and,decide_eq_true_eq]
    constructor
    · intro smaller
      apply Finset.mem_biUnion.mpr
      refine ⟨i,Finset.mem_univ _,?_⟩
      exact Finset.mem_image.mpr ⟨⟨k.val,smaller⟩,Finset.mem_univ _,Prod.ext rfl (Fin.ext rfl)⟩
    · intro h
      obtain ⟨site,_,mem⟩ := Finset.mem_biUnion.mp h
      obtain ⟨u,_,eq⟩ := Finset.mem_image.mp mem
      have sites := congrArg Prod.fst eq
      have slots := congrArg (fun a : Slot m D => a.2.val) eq
      change site=i at sites
      change u.val=k.val at slots
      rw [←slots,←sites]; exact u.isLt
  · simpa only [active,charge,hc,List.length_finRange]

theorem length_bound (z : Fin m → ℕ) : (active (D:=D) z).value.length ≤ m*D := by
  obtain ⟨he,_⟩ := rows_spec z (List.finRange D) (List.finRange m)
  change (rows z (List.finRange D) (List.finRange m)).value.length ≤ _
  rw [he]
  simpa only [List.length_product,List.length_finRange] using
    List.length_filter_le (fun a : Slot m D => decide (a.2.val < z a.1)) (List.finRange m ×ˢ List.finRange D)

def present {A : Type*} (xs : List A) (h : xs.Nodup) : Finset A := ⟨xs,h⟩

@[simp] theorem present_mem {A : Type*} (xs : List A) (h : xs.Nodup) (x : A) :
    x∈present xs h ↔ x∈xs := Iff.rfl

end UFL.FrontListGrid
