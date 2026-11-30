import UFL.OuterBitmapPipeline

/-! Run the verified priced rational threshold, packing and representative
    selection routines on projected slot bitmaps. The proof records both
    the exact represented solution and the actual composed counter. -/
namespace UFL.OuterBitmapTerminal
open Finset UFL.BoundaryMeter UFL.OuterWord UFL.OuterChoice UFL.BoundaryRanks
open UFL.OuterBitmapPipeline UFL.RationalProblem UFL.OuterBitmap UFL.OuterSetSlots
open scoped BigOperators

def pick {b A k} {w : Fin m → ℚ} (cost : ∀ i,Form b A (w i) k) (fallback : Fin m)
    (S : Finset (Fin m)) (L : ℕ) : Work (Fin m) :=
  if h : S.Nonempty then choose cost S h L else ⟨fallback,L⟩

theorem pick_spec {b A k} {w : Fin m → ℚ} (cost : ∀ i,Form b A (w i) k) (fb : Fin m)
    (S : Finset (Fin m)) (L : ℕ) : (pick cost fb S L).value=rep w fb S ∧
    (pick cost fb S L).ticks ≤ chooseBudget m b A k L := by
  by_cases h : S.Nonempty
  · simpa only [pick,rep,dif_pos h] using choose_spec cost S h L
  · simp only [pick,rep,dif_neg h,true_and,chooseBudget]; omega

def opened {b A k} (p : Instance m n) (hm : 0 < m) {R : Fin n → ℚ} {w : Fin m → ℚ}
    (dist : ∀ j i,Form b A (p.d j i) 1) (radius : ∀ j,Form b A (R j) 1)
    (cost : ∀ i,Form b A (w i) k) (five : ScoreBits.Fits 5 b)
    (balls : Vector (Finset (Fin m)) n) (active : Matrix) (L : ℕ) : Work (Finset (Fin m)) :=
  let projection := project true active
  let sites := unpack m projection.value
  let u := OuterTerminal.unserved dist radius five sites L
  let c := OuterTerminal.pack radius balls.get L u.value.card u.value
  let picks := BoundaryMeter.map (fun j ↦ pick cost ⟨0,hm⟩ (balls.get j) L) (items Fin.val Fin.val_injective c.value)
  ⟨sites∪picks.value.toFinset,projection.ticks+u.ticks+c.ticks+picks.ticks+(m+n+3)*L⟩

def limit (m n D b A k L : ℕ) := m*(2*D+3)+1+
  (n*(m*(budget b A 5+2))+(n+2)*L)+n*OuterTerminal.packUnit m n b A L+
  n*chooseBudget m b A k L+(m+n+3)*L

theorem spec {b A k D} (p : Instance m n) (hm : 0 < m) {R : Fin n → ℚ} {w : Fin m → ℚ}
    (dist : ∀ j i,Form b A (p.d j i) 1) (radius : ∀ j,Form b A (R j) 1)
    (cost : ∀ i,Form b A (w i) k) (five : ScoreBits.Fits 5 b)
    (balls : Vector (Finset (Fin m)) n) (active : Matrix) (L : ℕ)
    (a : Finset (Fin m × Fin D)) (shape : active=slotRows a) :
    (opened p hm dist radius cost five balls active L).value=OuterBitmapPipeline.opened p hm R w balls active ∧
    (opened p hm dist radius cost five balls active L).ticks≤limit m n D b A k L := by
  let sites := sitesFrom m true active
  let u := OuterTerminal.unserved dist radius five sites L
  let c := OuterTerminal.pack radius balls.get L u.value.card u.value
  let xs := items Fin.val Fin.val_injective c.value
  let pick1 := fun j ↦ pick cost ⟨0,hm⟩ (balls.get j) L
  let picks := BoundaryMeter.map pick1 xs
  obtain ⟨ue,uc⟩ := OuterTerminal.unserved_spec dist radius five sites L
  obtain ⟨ce,cc⟩ := OuterTerminal.pack_spec radius balls.get L u.value.card u.value
  change u.value=_ at ue
  change u.ticks≤_ at uc
  change c.value=_ at ce
  change c.ticks≤_ at cc
  have ev : (fun j ↦ (pick1 j).value)=(fun j ↦ rep w ⟨0,hm⟩ (balls.get j)) :=
    funext (fun j ↦ (pick_spec cost _ _ L).1)
  constructor
  · change sites ∪ picks.value.toFinset=_
    have image : picks.value.toFinset=c.value.image (fun j ↦ rep w ⟨0,hm⟩ (balls.get j)) := by
      ext i; simp only [picks,map_value,ev,List.mem_toFinset,List.mem_map,Finset.mem_image,xs,items_mem]
    rw [image,ce,ue]; rfl
  · have proj : (project true active).ticks ≤ m*(2*D+3)+1 := by
      rw [shape]; exact (integralRow a).2
    have count : u.value.card≤n := by simpa using u.value.card_le_univ
    have countC : c.value.card≤n := by simpa using c.value.card_le_univ
    have choose := BoundaryPrepare.map_ticks_le pick1 xs (chooseBudget m b A k L) (fun j ↦ (pick_spec cost _ _ L).2)
    change picks.ticks≤_ at choose
    have xbound : xs.length≤n := (items_length Fin.val Fin.val_injective c.value).trans_le countC
    have pc := choose.trans (Nat.mul_le_mul_right _ xbound)
    have ccap := cc.trans (Nat.mul_le_mul_right _ count)
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add proj uc) ccap) pc) _

end UFL.OuterBitmapTerminal
