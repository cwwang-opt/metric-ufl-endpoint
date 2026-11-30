import UFL.OuterPrice
import UFL.BoundaryMeter
import Mathlib.Data.Finset.Sort

/-! Set operations on literal characteristic bits in increasing site/customer order.
    The specification mentions finite sets; the programs read only bit lists. -/
namespace UFL.OuterBitmap
open UFL.BoundaryMeter UFL.BinaryWords Finset

def mask (s : Finset (Fin n)) := List.ofFn (fun i ↦ decide (i∈s))

def zip (op : Bool → Bool → Bool) : List Bool → List Bool → Work (List Bool)
  | x::xs,y::ys => let r := zip op xs ys; ⟨op x y::r.value,r.ticks+4⟩
  | _,_ => ⟨[],1⟩

theorem zip_spec (op : Bool → Bool → Bool) (x y : Fin n → Bool) :
    (zip op (List.ofFn x) (List.ofFn y)).value=List.ofFn (fun i ↦ op (x i) (y i)) ∧
    (zip op (List.ofFn x) (List.ofFn y)).ticks=4*n+1 := by
  induction n with
  | zero => simp [zip]
  | succ n ih =>
    obtain ⟨hv,hc⟩ := ih (fun i ↦ x i.succ) (fun i ↦ y i.succ)
    simp only [List.ofFn_succ,zip,List.cons.injEq,true_and]
    exact ⟨hv,by omega⟩

theorem union (s t : Finset (Fin n)) :
    (zip (· || ·) (mask s) (mask t)).value=mask (s∪t) ∧ (zip (· || ·) (mask s) (mask t)).ticks=4*n+1 := by
  obtain ⟨h,c⟩ := zip_spec (· || ·) (fun i ↦ decide (i∈s)) (fun i ↦ decide (i∈t))
  refine ⟨h.trans (congrArg List.ofFn (funext (fun i ↦ ?_))),c⟩
  by_cases a : i∈s <;> by_cases b : i∈t <;> simp [a,b]

theorem intersect (s t : Finset (Fin n)) :
    (zip (· && ·) (mask s) (mask t)).value=mask (s∩t) ∧ (zip (· && ·) (mask s) (mask t)).ticks=4*n+1 := by
  obtain ⟨h,c⟩ := zip_spec (· && ·) (fun i ↦ decide (i∈s)) (fun i ↦ decide (i∈t))
  refine ⟨h.trans (congrArg List.ofFn (funext (fun i ↦ ?_))),c⟩
  by_cases a : i∈s <;> by_cases b : i∈t <;> simp [a,b]

theorem difference (s t : Finset (Fin n)) :
    (zip (fun x y ↦ x && !y) (mask s) (mask t)).value=mask (s\t) ∧
    (zip (fun x y ↦ x && !y) (mask s) (mask t)).ticks=4*n+1 := by
  obtain ⟨h,c⟩ := zip_spec (fun x y ↦ x && !y) (fun i ↦ decide (i∈s)) (fun i ↦ decide (i∈t))
  refine ⟨h.trans (congrArg List.ofFn (funext (fun i ↦ ?_))),c⟩
  by_cases a : i∈s <;> by_cases b : i∈t <;> simp [a,b]

/-- The complete scan has an input-independent count; each flag is inspected. -/
def foldBits (op : Bool → Bool → Bool) (base : Bool) : List Bool → Work Bool
  | [] => ⟨base,1⟩
  | x::xs => let r := foldBits op base xs; ⟨op x r.value,r.ticks+2⟩

theorem fold_ticks (op : Bool → Bool → Bool) (base : Bool) (xs : List Bool) :
    (foldBits op base xs).ticks=2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [foldBits,ih,List.length_cons]; omega

theorem any_spec (x : Fin n → Bool) :
    (foldBits (· || ·) false (List.ofFn x)).value=true ↔ ∃ i,x i=true := by
  induction n with
  | zero => simp [foldBits]
  | succ n ih => simp only [List.ofFn_succ,foldBits,Bool.or_eq_true,Fin.exists_fin_succ,ih]

theorem all_spec (x : Fin n → Bool) :
    (foldBits (· && ·) true (List.ofFn x)).value=true ↔ ∀ i,x i=true := by
  induction n with
  | zero => simp [foldBits]
  | succ n ih => simp only [List.ofFn_succ,foldBits,Bool.and_eq_true,Fin.forall_fin_succ,ih]

def apart (xs ys : List Bool) : Work Bool :=
  let common := zip (· && ·) xs ys
  let test := foldBits (· || ·) false common.value
  ⟨!test.value,common.ticks+test.ticks+1⟩

theorem apart_spec (s t : Finset (Fin n)) :
    ((apart (mask s) (mask t)).value=true ↔ Disjoint s t) ∧ (apart (mask s) (mask t)).ticks=6*n+3 := by
  obtain ⟨h,c⟩ := intersect s t
  have e := any_spec (fun i ↦ decide (i∈s∩t))
  constructor
  · simp only [apart,h,Bool.not_eq_true']
    change (foldBits (· || ·) false (mask (s∩t))).value=false ↔ _
    rw [Bool.eq_false_iff]
    change (¬(foldBits (· || ·) false (List.ofFn (fun i ↦ decide (i∈s∩t)))).value=true) ↔ _
    rw [e,Finset.disjoint_left]; simp
  · change (zip (· && ·) (mask s) (mask t)).ticks+(foldBits (· || ·) false
      (zip (· && ·) (mask s) (mask t)).value).ticks+1=6*n+3
    rw [c,h,fold_ticks]
    simp only [mask,List.length_ofFn]
    omega

def rowMap (f : α → Work β) : List α → Work (List β)
  | [] => ⟨[],1⟩
  | x::xs => let a := f x; let r := rowMap f xs; ⟨a.value::r.value,a.ticks+r.ticks+2⟩

theorem rowMap_spec (f : α → Work β) (xs : List α) (K : ℕ) (h : ∀ x∈xs,(f x).ticks≤K) :
    (rowMap f xs).value=xs.map (fun x ↦ (f x).value) ∧ (rowMap f xs).ticks ≤ xs.length*(K+2)+1 := by
  induction xs with
  | nil => simp [rowMap]
  | cons x xs ih =>
    obtain ⟨ev,cap⟩ := ih (fun a ha ↦ h a (List.mem_cons_of_mem _ ha))
    have hh := h x List.mem_cons_self
    refine ⟨by simp only [rowMap,List.map_cons,ev],?_⟩
    simp only [rowMap,List.length_cons,Nat.succ_mul]; omega

/-- Rows are already in the order of the first coordinate. 'all' projects
    fully open slots and 'any' projects ownership balls to actual sites. -/
def project (full : Bool) (rows : List (List Bool)) : Work (List Bool) :=
  rowMap (if full then foldBits (· && ·) true else foldBits (· || ·) false) rows

theorem project_spec (x : Fin m → Fin D → Bool) (full : Bool) :
    let rows := List.ofFn (fun i ↦ List.ofFn (x i))
    (project full rows).value=List.ofFn (fun i ↦ if full then decide (∀ j,x i j=true) else decide (∃ j,x i j=true)) ∧
    (project full rows).ticks ≤ m*((2*D+1)+2)+1 := by
  let rows := List.ofFn (fun i ↦ List.ofFn (x i))
  cases full with
  | false =>
    obtain ⟨hv,hc⟩ := rowMap_spec (foldBits (· || ·) false) rows (2*D+1) (by
      intro s hs; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs; simp [fold_ticks])
    refine ⟨?_,by simpa [project,rows] using hc⟩
    rw [show (project false rows).value=_ from hv,List.map_ofFn]
    apply congrArg List.ofFn; funext i
    exact Bool.eq_iff_iff.mpr (by simpa using any_spec (x i))
  | true =>
    obtain ⟨hv,hc⟩ := rowMap_spec (foldBits (· && ·) true) rows (2*D+1) (by
      intro s hs; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs; simp [fold_ticks])
    refine ⟨?_,by simpa [project,rows] using hc⟩
    rw [show (project true rows).value=_ from hv,List.map_ofFn]
    apply congrArg List.ofFn; funext i
    exact Bool.eq_iff_iff.mpr (by simpa using all_spec (x i))

def survivors (rows : List (List Bool)) (picked active : List Bool) : Work (List Bool) :=
  let flags := rowMap (apart picked) rows
  let out := zip (· && ·) active flags.value
  ⟨out.value,flags.ticks+out.ticks⟩

theorem survivors_spec (B : Fin n → Finset (Fin m)) (i : Fin n) (U : Finset (Fin n)) :
    let r := survivors (List.ofFn fun j ↦ mask (B j)) (mask (B i)) (mask U)
    r.value=mask (U.filter (fun j ↦ Disjoint (B i) (B j))) ∧ r.ticks≤n*(6*m+3+2)+1+(4*n+1) := by
  let rows := List.ofFn fun j ↦ mask (B j)
  let flags := rowMap (apart (mask (B i))) rows
  obtain ⟨hv,hc⟩ := rowMap_spec (apart (mask (B i))) rows (6*m+3) (by
    intro ys hy; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy; exact (apart_spec (B i) (B j)).2.le)
  let f := fun j ↦ decide (Disjoint (B i) (B j))
  have ef : flags.value=List.ofFn f := by
    rw [show flags.value=_ from hv,List.map_ofFn]; apply congrArg List.ofFn; funext j
    exact Bool.eq_iff_iff.mpr (by simpa [f] using (apart_spec (B i) (B j)).1)
  obtain ⟨z,k⟩ := zip_spec (· && ·) (fun j ↦ decide (j∈U)) f
  have out : (zip (· && ·) (mask U) flags.value).value=mask (U.filter (fun j ↦ Disjoint (B i) (B j))) := by
    rw [ef]; unfold mask; rw [z]; apply congrArg List.ofFn; funext j
    simp [f]
  exact ⟨out,Nat.add_le_add (by simpa [rows] using hc) (by rw [ef]; exact k.le)⟩

end UFL.OuterBitmap
