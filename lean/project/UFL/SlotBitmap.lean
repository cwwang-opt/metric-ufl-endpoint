import UFL.BitmapRows
import UFL.OuterSetSlots
import Mathlib.Data.List.OfFn

/-! Convert original-index slot lists to the row layout consumed by terminal
    opening. All bits of the result come from the supplied identifiers. -/
namespace UFL.SlotBitmap
open UFL.BoundaryMeter UFL.BinaryWords UFL.OuterEnumerate
open UFL.OuterSetSlots UFL.BitmapRows

def serial : ℕ → Work (List Bool)
  | 0 => ⟨[],1⟩
  | k+1 =>
    let r := serial k
    let a := advance r.value
    ⟨a.value,r.ticks+a.ticks+2⟩

theorem serial_spec (k : ℕ) : val (serial k).value=k ∧ (serial k).value.length ≤ k ∧
    (serial k).ticks ≤ (k+1)*(k+1)+k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨v,l,c⟩ := advance_spec (serial k).value
    change val (advance (serial k).value).value=_ ∧
      (advance (serial k).value).value.length ≤ _ ∧
      (serial k).ticks+(advance (serial k).value).ticks+2 ≤ _
    refine ⟨v.trans (congrArg (·+1) ih.1),by omega,?_⟩
    nlinarith only [c,ih.2.1,ih.2.2]

def identifiers (e : α ≃ Fin M) : List α → Work (List (List Bool))
  | [] => ⟨[],1⟩
  | x::xs =>
    let a := serial (e x).val
    let r := identifiers e xs
    ⟨a.value::r.value,a.ticks+r.ticks+2⟩

def idPrice (M : ℕ) := (M+1)*(M+1)+M+2

theorem identifiers_spec (e : α ≃ Fin M) (xs : List α) :
    (identifiers e xs).value.map val=xs.map (fun x ↦ (e x).val) ∧
    (identifiers e xs).ticks ≤ xs.length*idPrice M+1 := by
  induction xs with
  | nil => exact ⟨rfl,by simp [identifiers]⟩
  | cons a as ih =>
    obtain ⟨v,_,c⟩ := serial_spec (e a).val
    have he : (e a).val ≤ M := (e a).isLt.le
    have lim : (serial (e a).val).ticks+2 ≤ idPrice M := by
      unfold idPrice
      gcongr
      exact c.trans (by gcongr)
    refine ⟨by simp only [identifiers,List.map_cons,v,ih.1],?_⟩
    change (serial (e a).val).ticks+(identifiers e as).ticks+2 ≤ (as.length+1)*idPrice M+1
    rw [Nat.succ_mul]; omega

def splitRow : ℕ → List Bool → Work (List Bool × List Bool)
  | 0,s => ⟨([],s),1⟩
  | _+1,[] => ⟨([],[]),1⟩
  | k+1,b::bs =>
    let r := splitRow k bs
    ⟨(b::r.value.1,r.value.2),r.ticks+2⟩

theorem split_spec (xs tail : List Bool) :
    (splitRow xs.length (xs++tail)).value=(xs,tail) ∧
    (splitRow xs.length (xs++tail)).ticks=2*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    constructor
    · change (x::(splitRow xs.length (xs++tail)).value.1,(splitRow xs.length (xs++tail)).value.2)=_
      rw [ih.1]
    · change (splitRow xs.length (xs++tail)).ticks+2=2*(xs.length+1)+1
      rw [ih.2]; omega

def reshape (D : ℕ) : ℕ → List Bool → Work (List (List Bool))
  | 0,_ => ⟨[],1⟩
  | m+1,bits =>
    let a := splitRow D bits
    let r := reshape D m a.value.2
    ⟨a.value.1::r.value,a.ticks+r.ticks+2⟩

theorem shape (D : ℕ) (rs : List (List Bool)) (hw : ∀ r∈rs,r.length=D) :
    (reshape D rs.length rs.flatten).value=rs ∧
    (reshape D rs.length rs.flatten).ticks=rs.length*(2*D+3)+1 := by
  induction rs with
  | nil => exact ⟨rfl,by simp [reshape]⟩
  | cons r xs ih =>
    obtain ⟨a,b⟩ := split_spec r xs.flatten
    rw [hw r List.mem_cons_self] at a b
    obtain ⟨v,c⟩ := ih fun t ht ↦ hw t (List.mem_cons_of_mem _ ht)
    constructor
    · change (splitRow D (r++xs.flatten)).value.1::
          (reshape D xs.length (splitRow D (r++xs.flatten)).value.2).value=r::xs
      rw [a]; exact congrArg (List.cons r) v
    · change (splitRow D (r++xs.flatten)).ticks+
          (reshape D xs.length (splitRow D (r++xs.flatten)).value.2).ticks+2=_
      rw [a,b]; change 2*D+1+(reshape D xs.length xs.flatten).ticks+2=(xs.length+1)*(2*D+3)+1
      rw [c]; ring

theorem flattened (s : Finset (Fin m × Fin D)) :
    List.ofFn (fun i : Fin (m*D) ↦ decide (finProdFinEquiv.symm i∈s))=(slotRows s).flatten := by
  rw [List.ofFn_mul]
  unfold slotRows
  congr 1
  apply congrArg List.ofFn; funext i
  apply congrArg List.ofFn; funext j
  have cap : i.val*D+j.val < m*D := by
    have h := (finProdFinEquiv (i,j)).isLt
    change j.val + D*i.val < m*D at h
    simpa only [Nat.mul_comm D i.val,Nat.add_comm j.val] using h
  have eq : (⟨i.val*D+j.val,cap⟩ : Fin (m*D))=finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*D+j.val=j.val+D*i.val
    ac_rfl
  simp only [eq,Equiv.symm_apply_apply]

def convert (xs : List (Fin m × Fin D)) :=
  let ids := identifiers finProdFinEquiv xs
  let f := BitmapInput.build (m*D) ids.value
  let r := reshape D m f.value
  (⟨r.value,ids.ticks+f.ticks+r.ticks⟩ : Work (List (List Bool)))

theorem convert_spec (s : Finset (Fin m × Fin D)) (xs : List (Fin m × Fin D))
    (hn : xs.Nodup) (hs : ∀ x,x∈xs ↔ x∈s) :
    (convert xs).value=slotRows s ∧
    (convert xs).ticks ≤ xs.length*idPrice (m*D)+1+BitmapInput.limit (m*D) (m*D)+
      (m*(2*D+3)+1) := by
  obtain ⟨ie,ic⟩ := identifiers_spec finProdFinEquiv xs
  let inp : Listed finProdFinEquiv s := ⟨xs,hn,hs,_,ie⟩
  obtain ⟨v,c⟩ := row finProdFinEquiv s inp
  change (BitmapInput.build (m*D) (identifiers finProdFinEquiv xs).value).value=_ at v
  change (BitmapInput.build (m*D) (identifiers finProdFinEquiv xs).value).ticks ≤ _ at c
  rw [flattened] at v
  have width : ∀ r∈slotRows s,r.length=D := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact List.length_ofFn
  obtain ⟨y,t⟩ := shape D (slotRows s) width
  simp only [slotRows,List.length_ofFn] at y t
  change (reshape D m (slotRows s).flatten).value=_ at y
  change (reshape D m (slotRows s).flatten).ticks=_ at t
  constructor
  · change (reshape D m (BitmapInput.build (m*D) (identifiers finProdFinEquiv xs).value).value).value=_
    rw [v]; exact y
  · change (identifiers finProdFinEquiv xs).ticks+(BitmapInput.build (m*D) (identifiers finProdFinEquiv xs).value).ticks+
        (reshape D m (BitmapInput.build (m*D) (identifiers finProdFinEquiv xs).value).value).ticks ≤ _
    rw [v,t]
    omega

#print axioms convert_spec
end UFL.SlotBitmap
