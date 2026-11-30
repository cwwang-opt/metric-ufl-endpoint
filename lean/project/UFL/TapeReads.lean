import UFL.WordAddresses

/-! Finite indexed reads from a binary-addressed, flat, delimited tape. -/
namespace UFL.CachedReadTrace
open UFL.WordStore UFL.BinaryWords

@[simp] theorem encoded_length (w n : ℕ) : (encode w n).length=w := by
  induction w generalizing n with | zero => rfl | succ k ih => simp [encode,ih]

def address (i : Fin M) : BinaryRequest := ⟨encode M i.val,none⟩

theorem address_spec (i : Fin M) : (address i).address.length=M ∧ val (address i).address=i.val :=
  ⟨encoded_length _ _,encode_val _ _ (i.isLt.trans_le (Nat.le_of_lt Nat.lt_two_pow_self))⟩

private theorem decoded (i : Fin M) : decodeRequest (address i)=⟨List.replicate i.val (),none⟩ := by
  have h := cursor_eq (decodeCursor (address i).address).1
  rw [decode_length,(address_spec i).2] at h
  exact congrArg (fun x ↦ Request.mk x none) h

private theorem one_read (store : List Word) (i : Fin M) (hn : store.length=M) :
    let out := access (List.replicate i.val ()) none (wire store)
    out.old=store[i.val]'(hn ▸ i.isLt) ∧ out.tape=wire store := by
  have hi : i.val < store.length := hn ▸ i.isLt
  let pre := store.take i.val
  let aft := store.drop (i.val+1)
  let x := store[i.val]
  have hs : pre++x::aft=store := by dsimp only [pre,x,aft]; rw [List.getElem_cons_drop,List.take_append_drop]
  have hl : pre.length=i.val := by simp [pre,Nat.min_eq_left hi.le]
  have hh := access_at pre x aft none
  exact ⟨by simpa only [hl,hs] using congrArg Access.old hh,
    by simpa only [hl,Option.getD_none,hs] using congrArg Access.tape hh⟩

private theorem word_answers (a : List (Fin M)) (store : List Word) (hn : store.length=M) :
    let out := execute (a.map (fun i ↦ decodeRequest (address i))) (wire store)
    out.answers=a.map (fun i ↦ store[i.val]'(hn ▸ i.isLt)) ∧ out.finalTape=wire store := by
  induction a with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    have h := one_read store i hn
    simpa only [List.map_cons,execute,decoded,h.1,h.2,List.cons.injEq,true_and] using ih

theorem reads (a : List (Fin M)) (f : Fin M → Word) (W : ℕ) (hf : ∀ i, (f i).length ≤ W) :
    let out := runBinary (a.map address) (wire (List.ofFn f))
    out.answers=a.map f ∧ out.finalTape=wire (List.ofFn f) ∧
      out.ticks ≤ a.length*((M*(3*M+3)+1)+(4*(M*(W+1))+2*W+1)) := by
  have hn : (List.ofFn f).length=M := List.length_ofFn
  have hw : ∀ w ∈ List.ofFn f, w.length ≤ W := by
    intro w h; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; exact hf i
  have haddr (r : BinaryRequest) (hr : r ∈ a.map address) : r.address.length ≤ M ∧ val r.address < M := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr; exact ⟨(address_spec i).1.le,by rw [(address_spec i).2]; exact i.isLt⟩
  have hwrite (r : BinaryRequest) (hr : r ∈ a.map address) (v : Word) (hv : v ∈ r.write) : v.length ≤ W := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr; simp [address] at hv
  have h := binary_execution_bound M W M _ _ hn hw haddr hwrite
  obtain ⟨_,_,_,_,_,hc⟩ := h
  have prep := (prepare_spec _ M M (fun r hr ↦ ⟨(haddr r hr).1,(haddr r hr).2.le⟩)).1
  have hv := word_answers a (List.ofFn f) hn
  simp only [List.getElem_ofFn] at hv
  refine ⟨?_,?_,by simpa only [List.length_map] using hc⟩
  · simpa [runBinary,prep,List.map_map,Function.comp_def] using hv.1
  · simpa [runBinary,prep,List.map_map,Function.comp_def] using hv.2

end UFL.CachedReadTrace
