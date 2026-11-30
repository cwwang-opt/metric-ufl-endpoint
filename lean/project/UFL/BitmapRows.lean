import UFL.BitmapInput

/-! Assemble all prepared customer rows from actual lists of encoded keys.
    The bound includes address generation, copying and comparing keys, and
    construction of all output rows. -/
namespace UFL.BitmapRows
open UFL.BoundaryMeter UFL.BinaryWords UFL.BitmapInput
variable {α : Type} [DecidableEq α]

structure Listed (e : α ≃ Fin M) (s : Finset α) where
  items : List α
  nodup : items.Nodup
  members : ∀ x,x∈items ↔ x∈s
  words : List (List Bool)
  identifiers : words.map val=items.map (fun x ↦ (e x).val)

theorem row (e : α ≃ Fin M) (s : Finset α) (x : Listed e s) :
    (build M x.words).value=List.ofFn (fun i ↦ decide (e.symm i∈s)) ∧
      (build M x.words).ticks ≤ limit M M := by
  let is := x.items.map e
  have haddr : x.words.map val=is.map Fin.val := by
    simpa only [is,List.map_map,Function.comp_def] using x.identifiers
  have hm (i : Fin M) : i∈is ↔ i∈s.image e := by
    simp only [is,List.mem_map,Finset.mem_image]
    exact exists_congr fun a ↦ and_congr_left fun _ ↦ x.members a
  obtain ⟨v,c⟩ := build_spec is x.words (s.image e) haddr hm
  have nodup : is.Nodup := x.nodup.map e.injective
  have lc : is.length ≤ M := by
    have cap : is.toFinset.card ≤ M := by simpa using (Finset.card_le_univ is.toFinset)
    rwa [List.toFinset_card_of_nodup nodup] at cap
  have ev (i : Fin M) : i∈s.image e ↔ e.symm i∈s := by
    constructor
    · rintro hi
      obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hi
      simpa only [←eq,Equiv.symm_apply_apply] using hj
    · intro h
      exact Finset.mem_image.mpr ⟨e.symm i,h,e.apply_symm_apply i⟩
  refine ⟨v.trans ?_,c.trans ?_⟩
  · congr 1; funext i; simp only [ev]
  · unfold limit; gcongr

def convert (M : ℕ) : List (List (List Bool)) → Work (List (List Bool))
  | [] => ⟨[],1⟩
  | w::ws =>
    let x := build M w
    let y := convert M ws
    ⟨x.value::y.value,x.ticks+y.ticks+2⟩

theorem all_rows (e : α ≃ Fin M) (sets : ι → Finset α) (inputs : (i : ι) → Listed e (sets i)) (ids : List ι) :
    let out := convert M (ids.map (fun i ↦ (inputs i).words))
    out.value=ids.map (fun i ↦ List.ofFn (fun j ↦ decide (e.symm j∈sets i))) ∧
      out.ticks ≤ ids.length*(limit M M+2)+1 := by
  induction ids with
  | nil => simp [convert]
  | cons i ids ih =>
    obtain ⟨he,hw⟩ := row e (sets i) (inputs i)
    obtain ⟨ht,hc⟩ := ih
    simp only [List.map_cons,convert,he,ht,List.length_cons,Nat.succ_mul,true_and]
    omega

#print axioms all_rows
end UFL.BitmapRows
