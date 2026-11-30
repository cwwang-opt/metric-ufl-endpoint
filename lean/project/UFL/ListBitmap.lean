import UFL.BoundaryMeter
import UFL.BinaryWork
import Mathlib.Logic.Equiv.Fin.Basic

/-! Convert an actual list of field identifiers to a bitmap. The comparison
    scans the literal bits of each supplied identifier. No lookups in the
    target abstract set are made by the conversion program. -/
namespace UFL.ListBitmap
open UFL.BoundaryMeter UFL.BinaryWords

def equal : List Bool → List Bool → Work Bool
  | [],[] => ⟨true,1⟩
  | [],_::_ => ⟨false,1⟩
  | _::_,[] => ⟨false,1⟩
  | b::bs,c::cs =>
    let tail := equal bs cs
    ⟨(b==c) && tail.value,tail.ticks+3⟩

theorem equal_spec (xs ys : List Bool) :
    (equal xs ys).value=decide (xs=ys) ∧ (equal xs ys).ticks ≤ 3*xs.length+1 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [equal]
  | cons b bs ih =>
    cases ys with
    | nil => simp [equal]
    | cons c cs =>
      obtain ⟨he,hc⟩ := ih cs
      refine ⟨?_,?_⟩
      · cases b <;> cases c <;> simp [equal,he]
      · change (equal bs cs).ticks+3 ≤ 3*(bs.length+1)+1
        omega

def member (needle : List Bool) : List (List Bool) → Work Bool
  | [] => ⟨false,1⟩
  | w::ws =>
    let a := equal needle w
    let b := member needle ws
    ⟨a.value || b.value,a.ticks+b.ticks+2⟩

theorem member_spec (x : List Bool) (ys : List (List Bool)) :
    (member x ys).value=decide (x∈ys) ∧
    (member x ys).ticks ≤ ys.length*(3*x.length+3)+1 := by
  induction ys with
  | nil => simp [member]
  | cons y ys ih =>
    obtain ⟨he,hc⟩ := equal_spec x y
    refine ⟨?_,?_⟩
    · change ((equal x y).value || (member x ys).value) = decide (x∈y::ys)
      rw [he,ih.1]
      by_cases e : x=y <;> by_cases h : x∈ys <;> simp [List.mem_cons,e,h]
    · change (equal x y).ticks+(member x ys).ticks+2 ≤ (ys.length+1)*(3*x.length+3)+1
      rw [Nat.succ_mul]
      omega

def bitmap (keys : List (List Bool)) : List (List Bool) → Work (List Bool)
  | [] => ⟨[],1⟩
  | w::ws =>
    let b := member w keys
    let r := bitmap keys ws
    ⟨b.value::r.value,b.ticks+r.ticks+2⟩

theorem bitmap_spec (keys rows : List (List Bool)) (W : ℕ) (hw : ∀ w∈rows,w.length ≤ W) :
    (bitmap keys rows).value=rows.map (fun w ↦ decide (w∈keys)) ∧
    (bitmap keys rows).ticks ≤ rows.length*(keys.length*(3*W+3)+3)+1 := by
  induction rows with
  | nil => simp [bitmap]
  | cons w ws ih =>
    obtain ⟨he,hc⟩ := member_spec w keys
    obtain ⟨re,rc⟩ := ih fun a ha ↦ hw a (List.mem_cons_of_mem _ ha)
    have lw := hw w List.mem_cons_self
    have pc : keys.length*(3*w.length+3) ≤ keys.length*(3*W+3) := by gcongr
    refine ⟨by simp only [bitmap,he,re,List.map_cons],?_⟩
    change (member w keys).ticks+(bitmap keys ws).ticks+2 ≤ (ws.length+1)*(keys.length*(3*W+3)+3)+1
    rw [Nat.succ_mul]
    omega

def addr {M : ℕ} (i : Fin M) := encode M i.val

theorem injective (M : ℕ) : Function.Injective (@addr M) := by
  intro i j he
  apply Fin.ext
  have ev (k : Fin M) : val (addr k)=k.val := encode_val _ _ (k.isLt.trans_le (Nat.le_of_lt Nat.lt_two_pow_self))
  exact (ev i).symm.trans ((congrArg val he).trans (ev j))

def fromList (items : List (Fin M)) :=
  bitmap (items.map addr) (List.ofFn (@addr M))

theorem from_list (items : List (Fin M)) (s : Finset (Fin M)) (hs : ∀ i,i∈items ↔ i∈s) :
    (fromList items).value=List.ofFn (fun i ↦ decide (i∈s)) ∧
    (fromList items).ticks ≤ M*(items.length*(3*M+3)+3)+1 := by
  have w : ∀ a∈List.ofFn (@addr M),a.length ≤ M := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact (BinaryWork.encode_length _ _).le
  obtain ⟨out,hc⟩ := bitmap_spec (items.map addr) (List.ofFn (@addr M)) M w
  have mem (i : Fin M) : addr i∈items.map addr ↔ i∈s := by
    rw [←hs i,List.mem_map]
    exact ⟨fun ⟨j,hj,h⟩ ↦ injective M h ▸ hj,fun hi ↦ ⟨i,hi,rfl⟩⟩
  refine ⟨?_,by simpa only [fromList,List.length_ofFn,List.length_map] using hc⟩
  change (bitmap _ _).value=_
  rw [out,List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_def,mem]

end UFL.ListBitmap
