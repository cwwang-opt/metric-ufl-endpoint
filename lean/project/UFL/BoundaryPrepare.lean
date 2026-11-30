import UFL.BoundaryRepeated
import UFL.ExecPipeline

/-! Copy visits, pruning reads, and the rank queries for the actual prepared LP row. -/

namespace UFL.BoundaryPrepare
open Finset UFL.BoundaryMeter UFL.RationalProblem
variable {m n D : ℕ}

def copyCount (D : ℕ) (u τ : ℚ) (y : Fin m → ℚ) (i : Fin m) : Work ℕ :=
  let guard := call y i
  if τ ≤ guard.value then
    let x := call y i
    ⟨⌈Grid.inflated u x.value*D⌉₊,guard.ticks+x.ticks⟩
  else ⟨0,guard.ticks⟩

theorem copy_profile (D : ℕ) (u τ : ℚ) (y : Fin m → ℚ) (i : Fin m) :
    (copyCount D u τ y i).value=Prepare.copies D u τ y i ∧ (copyCount D u τ y i).ticks ≤ 2 := by
  by_cases h : τ ≤ y i <;> simp [copyCount,call,Prepare.copies,Prepare.trim,h]

def group (z : Fin m → ℕ) (hz : ∀ i,z i ≤ D) (i : Fin m) : Work (Finset (Fin m × Fin D)) :=
  let t := BoundaryMeter.map (call (fun a : Fin (z i) ↦ (i,Fin.castLE (hz i) a))) (List.finRange (z i))
  ⟨t.value.toFinset,t.ticks⟩

theorem group_value (z : Fin m → ℕ) (hz : ∀ i,z i ≤ D) (i : Fin m) :
    (group z hz i).value=BundleGrid.group z hz i := by
  ext a; simp [group,map_value,call,BundleGrid.group]

theorem group_ticks (z : Fin m → ℕ) (hz : ∀ i,z i ≤ D) (i : Fin m) : (group z hz i).ticks=z i := by
  simp only [group,map_calls,List.length_finRange]

theorem map_ticks_le {A B : Type*} (f : A → Work B) (xs : List A) (b : ℕ) (hf : ∀ a,(f a).ticks ≤ b) :
    (BoundaryMeter.map f xs).ticks ≤ xs.length*b := by
  induction xs with
  | nil => simp [BoundaryMeter.map]
  | cons a xs ih =>
    have ha := hf a
    simp only [BoundaryMeter.map,List.length_cons,Nat.succ_mul]
    omega

def unions {A : Type*} [DecidableEq A] : List (Finset A) → Finset A
  | [] => ∅
  | x::xs => x ∪ unions xs

theorem unions_mem {A : Type*} [DecidableEq A] (xs : List (Finset A)) (i : A) :
    i∈unions xs ↔ ∃ s∈xs,i∈s := by induction xs with
  | nil => simp [unions]
  | cons x xs ih => simp [unions,ih]

def active (z : Fin m → ℕ) (hz : ∀ i,z i ≤ D) : Work (Finset (Fin m × Fin D)) :=
  let t := BoundaryMeter.map (group z hz) (List.finRange m)
  ⟨unions t.value,t.ticks⟩

theorem active_profile (z : Fin m → ℕ) (hz : ∀ i,z i ≤ D) :
    (active z hz).value=BundleGrid.active z hz ∧ (active z hz).ticks ≤ m*D := by
  constructor
  · ext a; simp [active,unions_mem,map_value,group_value,BundleGrid.active]
  · have hh := map_ticks_le (group z hz) (List.finRange m) D (fun a ↦ (group_ticks z hz a).le.trans (hz a))
    simpa only [active,List.length_finRange] using hh

theorem cached_rows {u : ℚ} {y : Fin m → ℚ} {x d : Fin n → Fin m → ℚ} (P : Prepare.Data D u y x d)
    (j : Fin n) : (ExecPrepCache.cached P).S j=P.S j := by
  simp [ExecPrepCache.cached,ExecPrepCache.view,ExecPrepCache.freeze,Vector.get_eq_getElem]

theorem cached_A {u : ℚ} {y : Fin m → ℚ} {x d : Fin n → Fin m → ℚ} (P : Prepare.Data D u y x d) :
    (ExecPrepCache.cached P).A=P.A := rfl

theorem prepared_row (p : Instance m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) (j : Fin n) :
    let P := ExecPipeline.prepare p v hv hm hn
    P.S j=ExecSelect.firstK (fun i ↦ p.d j i.1) ExecPrepare.code ExecPrepare.code_inj (ExecPipeline.gridSize m) P.A := by
  unfold ExecPipeline.prepare
  generalize PrepParams.parameters m hm = parameters
  rcases parameters with ⟨hD,h0,h1,ht,hb,hg,hs,hms⟩
  simp only [cached_rows,cached_A]
  rfl

theorem nearest_row_profile (p : Instance m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) (j : Fin n) :
    let D := ExecPipeline.gridSize m
    let P := ExecPipeline.prepare p v hv hm hn
    let r := prefixRun (BoundaryRepeated.rankSearch (fun a ↦ p.d j a.1) ExecPrepare.code ExecPrepare.code_inj) D P.A
    r.value=P.S j ∧ r.ticks ≤ D*((m*D)*(2*(m*D)+2)) := by
  let D := ExecPipeline.gridSize m
  let P := ExecPipeline.prepare p v hv hm hn
  obtain ⟨he,hb⟩ := BoundaryRepeated.prefix_rank_bound (fun a ↦ p.d j a.1) ExecPrepare.code ExecPrepare.code_inj D P.A
  have hc : P.A.card ≤ m*D := by simpa using P.card_bound
  exact ⟨he.trans (prepared_row p v hv hm hn j).symm,
    hb.trans (Nat.mul_le_mul_left D
      (Nat.mul_le_mul hc (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc) 2)))⟩

end UFL.BoundaryPrepare
