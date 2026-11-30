import UFL.OuterBitmap

namespace UFL.OuterEnumerate
open UFL.BoundaryMeter UFL.BinaryWords UFL.OuterBitmap

def clone : List Bool → Work (List Bool)
  | [] => ⟨[],1⟩
  | b::bs => let t := clone bs; ⟨b::t.value,t.ticks+2⟩

theorem clone_spec (bs : List Bool) : (clone bs).value=bs ∧ (clone bs).ticks=2*bs.length+1 := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih => exact ⟨congrArg (List.cons b) ih.1,by simp only [clone,ih.2,List.length_cons]; omega⟩

/-- Increment a little-endian unsigned binary register, copying its complete output. -/
def advance : List Bool → Work (List Bool)
  | [] => ⟨[true],1⟩
  | false::bs => let t := clone bs; ⟨true::t.value,t.ticks+2⟩
  | true::bs => let t := advance bs; ⟨false::t.value,t.ticks+2⟩

theorem advance_spec (bs : List Bool) :
    val (advance bs).value=val bs+1 ∧ (advance bs).value.length≤bs.length+1 ∧ (advance bs).ticks≤2*bs.length+1 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [advance,clone_spec, (clone_spec bs).1,(clone_spec bs).2,val,bit,
      Bool.false_eq_true,↓reduceIte,List.length_cons,ih.1] <;> omega

def positions (start : ℕ) : List Bool → List ℕ
  | [] => []
  | f::fs => let t := positions (start+1) fs; if f then start::t else t

def emit (counter : List Bool) : List Bool → Work (List (List Bool))
  | [] => ⟨[],1⟩
  | b::bs =>
    let word := clone counter
    let next := advance counter
    let r := emit next.value bs
    ⟨if b then word.value::r.value else r.value,word.ticks+next.ticks+r.ticks+3⟩

theorem emit_spec (fs w : List Bool) :
    (emit w fs).value.map val=positions (val w) fs ∧
    (emit w fs).ticks≤fs.length*(6*(w.length+fs.length+2))+1 := by
  induction fs generalizing w with
  | nil => exact ⟨rfl,by simp [emit]⟩
  | cons f fs ih =>
    let n := advance w
    obtain ⟨e,c⟩ := ih n.value
    obtain ⟨ev,hl,hn⟩ := advance_spec w
    change n.value.length ≤ w.length+1 at hl
    change n.ticks ≤ 2*w.length+1 at hn
    have v : val n.value=val w+1 := ev
    constructor
    · have tail := e.trans (congrArg (fun k ↦ positions k fs) v)
      cases f with
      | false => exact tail
      | true => change val (clone w).value::(emit n.value fs).value.map val=val w::positions (val w+1) fs
                rw [(clone_spec w).1]; exact congrArg (List.cons (val w)) tail
    · let P := 6*(w.length+(fs.length+1)+2)
      have hcap : 6*(n.value.length+fs.length+2) ≤ P := by dsimp [P]; omega
      have tail := c.trans (Nat.add_le_add_right (Nat.mul_le_mul_left fs.length hcap) 1)
      have step : (clone w).ticks+n.ticks+3 ≤ P := by rw [(clone_spec w).2]; dsimp [P]; omega
      change (clone w).ticks+n.ticks+(emit n.value fs).ticks+3 ≤ (fs.length+1)*P+1
      rw [Nat.succ_mul]; omega

theorem position_range (f : ℕ → Bool) (k n : ℕ) :
    positions k ((List.range' k n).map f)=(List.range' k n).filter f := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => cases h : f k <;> simp [List.range'_succ,positions,h,ih]

theorem mask_indices (s : Finset (Fin n)) :
    let vals := s.image Fin.val
    (emit [] (mask s)).value.map val=vals.sort (· ≤ ·) ∧
    (emit [] (mask s)).ticks≤n*(6*(n+2))+1 := by
  let vals := s.image Fin.val
  let f := fun k ↦ decide (k∈vals)
  have masks : mask s=(List.range n).map f := by
    apply List.ext_getElem
    · simp [mask]
    · intro i hi hp
      have him : i<n := by simpa [mask] using hi
      have em : (⟨i,him⟩ : Fin n)∈s ↔ i∈vals := by
        refine ⟨fun h ↦ Finset.mem_image_of_mem Fin.val h,?_⟩
        intro h
        obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
        exact (Fin.ext e : j=⟨i,him⟩) ▸ hj
      simp only [mask,List.getElem_ofFn,List.getElem_map,List.getElem_range]
      by_cases e : i∈vals <;> simp [f,e,em]
  have sn : (List.range n).filter f=vals.sort (· ≤ ·) := by
    symm
    apply vals.sortedLT_sort.eq_of_mem_iff ((List.pairwise_lt_range.filter f).sortedLT)
    intro k
    have less (h : k∈vals) : k<n := by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact i.isLt
    simp [f]; exact less
  obtain ⟨v,c⟩ := emit_spec (mask s) []
  refine ⟨?_,by simpa [mask] using c⟩
  rw [v,masks]
  have h : positions 0 ((List.range n).map f)=(List.range n).filter f := by
    simpa [List.range'_eq_map_range] using position_range f 0 n
  exact h.trans sn

end UFL.OuterEnumerate
