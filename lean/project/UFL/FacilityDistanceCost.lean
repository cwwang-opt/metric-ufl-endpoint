import UFL.ScalarProgram
import UFL.MetricFeatures

/-! Compute the facility metric directly from the explicit customer table, with
    no construction of a quotient set of equal distances. -/
namespace UFL.FacilityDistanceCost
open UFL.ScalarProgram UFL.ScoreBits UFL.RatHeight UFL.MetricFeatures Finset

def row (x y : ℚ) : Expr := .node .high (.node .sub (.input x) (.input y)) (.node .sub (.input y) (.input x))

theorem row_value (x y : ℚ) : value (row x y)=|x-y| := by
  change max (x-y) (y-x)=|x-y|
  rw [abs_eq_max_neg]; congr 1; ring

def maximum (f : I → Expr) : List I → Expr
  | [] => .input 0
  | i::is => .node .high (f i) (maximum f is)

theorem maximum_le (f : I → Expr) (xs : List I) (v : ℚ) :
    value (maximum f xs) ≤ v ↔ 0 ≤ v ∧ ∀ i ∈ xs, value (f i) ≤ v := by
  induction xs with
  | nil => simp [maximum,value]
  | cons i is ih => simp only [maximum,value,gate,max_le_iff,ih,List.forall_mem_cons]; tauto

theorem maximum_nonneg (f : I → Expr) (xs : List I) : 0 ≤ value (maximum f xs) :=
  ((maximum_le f xs _).mp le_rfl).1

def pair (d : J → I → ℚ) (i k : I) (xs : List J) := maximum (fun j ↦ row (d j i) (d j k)) xs

theorem pair_value [Fintype J] (d : J → I → ℚ) (i k : I) (xs : List J) (h : ∀ j, j ∈ xs) :
    value (pair d i k xs)=pairDistance d i k := by
  let f := fun j ↦ row (d j i) (d j k)
  apply le_antisymm
  · apply (maximum_le _ _ _).mpr
    refine ⟨Finset.le_max' _ _ (mem_insert_self _ _),fun j _ ↦ ?_⟩
    rw [row_value]; exact Finset.le_max' (pairValues d i k) _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)))
  · have hall := (maximum_le f xs _).mp le_rfl
    have hv : pairDistance d i k ∈ pairValues d i k := Finset.max'_mem _ _
    rcases mem_insert.mp hv with hz|hr
    · rw [hz]; exact hall.1
    · obtain ⟨j,_,he⟩ := mem_image.mp hr
      rw [←he,←row_value]; exact hall.2 j (h j)

theorem pair_size (d : J → I → ℚ) (i k : I) (xs : List J) : size (pair d i k xs)=8*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons j js ih => change 7+size (pair d i k js)+1=8*(js.length+1)+1; omega

theorem pair_leaves (b : ℕ) (d : J → I → ℚ) (i k : I) (xs : List J) (hd : ∀ j l, Fits (d j l) b) :
    Leaves b (pair d i k xs) := by
  induction xs with
  | nil => exact zero_b _
  | cons j js ih => exact ⟨⟨⟨hd j i,hd j k⟩,hd j k,hd j i⟩,ih⟩

theorem execution [Fintype J] (b : ℕ) (d : J → I → ℚ) (i k : I) (xs : List J) (h : ∀ j, j ∈ xs)
    (hd : ∀ j l, Fits (d j l) b) :
    let L := 8*xs.length+1
    let out := execute b (L*(b+1)) (pair d i k xs) (pair_leaves b d i k xs hd)
      (Nat.mul_le_mul_right _ (pair_size d i k xs).le)
    out.value=pairDistance d i k ∧ out.cells ≤ L*perGate (L*(b+1)) :=
  ⟨(execute _ _ _ _ _).correct.trans (pair_value d i k xs h),
    (execute_cost _ _ _ _ _).trans (Nat.mul_le_mul_right _ (pair_size d i k xs).le)⟩

end UFL.FacilityDistanceCost
