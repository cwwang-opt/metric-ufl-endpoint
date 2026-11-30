import UFL.SlotBitmap
import UFL.FrontListPrepare

/-! Row-major flags from the actual grid preparation, including every original
    customer. These lists have the layout consumed by terminal opening. -/
namespace UFL.PreparedSlotRows
open UFL.BoundaryMeter UFL.FrontListPrepare UFL.FrontListGrid UFL.OuterSetSlots
variable {m n D B : ℕ} {A : Finset (Slot m D)} {S : Fin n → Finset (Slot m D)} {R : Fin n → ℚ}

structure Flags (n : ℕ) where
  active : List (List Bool)
  customer : Vector (List (List Bool)) n
  work : ℕ

def unitPrice (m D : ℕ) :=
  (m*D)*SlotBitmap.idPrice (m*D)+1+BitmapInput.limit (m*D) (m*D)+(m*(2*D+3)+1)

theorem single (s : Finset (Slot m D)) (xs : List (Slot m D)) (hn : xs.Nodup)
    (hs : ∀ p,p∈xs ↔ p∈s) :
    (SlotBitmap.convert xs).value=slotRows s ∧ (SlotBitmap.convert xs).ticks ≤ unitPrice m D := by
  obtain ⟨v,c⟩ := SlotBitmap.convert_spec s xs hn hs
  have cap : xs.length ≤ m*D := by
    have u := Finset.card_le_univ xs.toFinset
    simpa only [List.toFinset_card_of_nodup hn,Fintype.card_prod,Fintype.card_fin] using u
  exact ⟨v,c.trans (by unfold unitPrice; gcongr)⟩

@[noinline] def build (x : Tables m n D A S R B) : Flags n :=
  let a := SlotBitmap.convert x.live
  let cs := x.near.map (fun l ↦ SlotBitmap.convert l.value)
  ⟨a.value,cs.map Work.value,x.cells+a.ticks+(∑ j,(cs.get j).ticks)+3*n+2⟩

theorem spec (x : Tables m n D A S R B) :
    (build x).active=slotRows A ∧ (∀ j,(build x).customer.get j=slotRows (S j)) ∧
    (build x).work ≤ B+unitPrice m D+n*unitPrice m D+3*n+2 := by
  obtain ⟨a,b⟩ := single A x.live x.live_nodup x.live_mem
  have per (j : Fin n) := single (S j) (x.near.get j).value (x.near_nodup j) (x.near_mem j)
  have sum : (∑ j,(SlotBitmap.convert (x.near.get j).value).ticks) ≤ n*unitPrice m D := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ ↦ (per j).2)
  refine ⟨a,fun j ↦ ?_,?_⟩
  · simpa only [build,Vector.get_eq_getElem,Vector.getElem_map] using (per j).1
  · have cap := x.limited
    simp only [build,Vector.get_eq_getElem,Vector.getElem_map] at sum ⊢
    omega

#print axioms spec
end UFL.PreparedSlotRows
