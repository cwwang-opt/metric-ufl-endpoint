import UFL.ListBitmap
import UFL.OuterEnumerate

/-! Construct the domain addresses by a real little-endian counter, normalize
    variable-width input addresses, and scan each actual list into a bitmap. -/
namespace UFL.BitmapInput
open UFL.BoundaryMeter UFL.BinaryWords UFL.ListBitmap UFL.OuterEnumerate

def pad : ℕ → List Bool → Work (List Bool)
  | 0,_ => ⟨[],1⟩
  | w+1,[] => let r := pad w []; ⟨false::r.value,r.ticks+2⟩
  | w+1,c::cs => let r := pad w cs; ⟨c::r.value,r.ticks+2⟩

theorem pad_spec (W : ℕ) (xs : List Bool) :
    (pad W xs).value=encode W (val xs) ∧ (pad W xs).ticks=2*W+1 := by
  induction W generalizing xs with
  | zero => exact ⟨rfl,rfl⟩
  | succ w ih =>
    cases xs with
    | nil =>
      obtain ⟨h,c⟩ := ih []
      simp only [pad,h,c,val,encode]
      constructor <;> first | rfl | omega
    | cons b bs =>
      obtain ⟨h,c⟩ := ih bs
      have par : decide ((bit b+2*val bs)%2=1)=b := by
        cases b <;> simp [bit,Nat.add_mod]
      have half : (bit b+2*val bs)/2=val bs := by have := bit_lt b; omega
      change b::(pad w bs).value = decide ((bit b+2*val bs)%2=1)::encode w ((bit b+2*val bs)/2) ∧
        (pad w bs).ticks+2=2*(w+1)+1
      rw [h,c,par,half]
      exact ⟨rfl,by omega⟩

def normalize (W : ℕ) : List (List Bool) → Work (List (List Bool))
  | [] => ⟨[],1⟩
  | w::ws =>
    let a := pad W w
    let r := normalize W ws
    ⟨a.value::r.value,a.ticks+r.ticks+2⟩

theorem normalize_spec (W : ℕ) (xs : List (List Bool)) :
    (normalize W xs).value = (xs.map val).map (encode W) ∧
    (normalize W xs).ticks=xs.length*(2*W+3)+1 := by
  induction xs with
  | nil => simp [normalize]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := pad_spec W x
    refine ⟨by simp only [normalize,a,ih.1,List.map_cons],?_⟩
    simp only [normalize,b,ih.2,List.length_cons,Nat.succ_mul]
    omega

def domain (M : ℕ) := emit [] (List.replicate M true)

theorem positions_all (start M : ℕ) :
    positions start (List.replicate M true)=List.range' start M := by
  induction M generalizing start with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,positions,List.range'_succ,ih]

theorem domain_spec (M : ℕ) :
    (domain M).value.map val=List.range M ∧ (domain M).ticks ≤ M*(6*(M+2))+1 := by
  obtain ⟨a,b⟩ := emit_spec (List.replicate M true) []
  exact ⟨by simpa [domain,val,positions_all,List.range'_eq_map_range] using a,by simpa [domain] using b⟩

theorem indices (M : ℕ) : (List.range M).map (encode M)=List.ofFn (@addr M) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [addr]

def build (M : ℕ) (codes : List (List Bool)) : Work (List Bool) :=
  let ids := domain M
  let keys := normalize M codes
  let all := normalize M ids.value
  let r := bitmap keys.value all.value
  ⟨r.value,(M+1)+ids.ticks+keys.ticks+all.ticks+r.ticks⟩

def limit (M K : ℕ) :=
  (M+1)+(M*(6*(M+2))+1)+(K*(2*M+3)+1)+(M*(2*M+3)+1)+(M*(K*(3*M+3)+3)+1)

theorem build_spec (items : List (Fin M)) (codes : List (List Bool)) (s : Finset (Fin M))
    (hc : codes.map val=items.map Fin.val) (hs : ∀ i,i∈items ↔ i∈s) :
    (build M codes).value=List.ofFn (fun i ↦ decide (i∈s)) ∧
    (build M codes).ticks ≤ limit M items.length := by
  obtain ⟨dv,dc⟩ := domain_spec M
  obtain ⟨kv,kc⟩ := normalize_spec M codes
  obtain ⟨av,ac⟩ := normalize_spec M (domain M).value
  have dl : (domain M).value.length=M := by simpa using congrArg List.length dv
  have cl : codes.length=items.length := by simpa using congrArg List.length hc
  have eK : (normalize M codes).value=items.map addr := by
    rw [kv,hc,List.map_map]
    rfl
  have eA : (normalize M (domain M).value).value=List.ofFn (@addr M) := by rw [av,dv,indices]
  obtain ⟨v,b⟩ := from_list items s hs
  change (bitmap (items.map addr) _).value=_ at v
  change (bitmap (items.map addr) _).ticks ≤ _ at b
  simp only [build,eK,eA,kc,ac,cl,dl,v,true_and,limit]
  omega

#print axioms build_spec
end UFL.BitmapInput
