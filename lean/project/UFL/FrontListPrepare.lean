import UFL.FrontListPrefix
import UFL.FrontListGrid
import UFL.BinaryPreparing

namespace UFL.FrontListPrepare
open UFL.BoundaryMeter UFL.ScoreBits UFL.ExecPipeline UFL.FrontListGrid Finset
variable {m n D : ℕ}
set_option maxRecDepth 8000

def radius (b : ℕ) (d : Slot m D → ℚ) (h : ∀ i,Fits (d i) b) : List (Slot m D) → Work ℚ
  | [] => ⟨0,0⟩
  | a::xs =>
    let z := FrontListPrefix.choose b (fun i => -(d i)) (fun i => RatHeight.neg_fits (h i)) ExecPrepare.code a xs
    ⟨d z.value,z.ticks+1⟩

theorem radius_spec (b : ℕ) (d : Slot m D → ℚ) (hd : ∀ i,Fits (d i) b) (xs : List (Slot m D))
    (hne : xs.toFinset.Nonempty) :
    (radius b d hd xs).value=xs.toFinset.sup' hne d ∧ (radius b d hd xs).ticks ≤ xs.length*FrontListPrefix.cmpCost b+1 := by
  cases xs with
  | nil => simp at hne
  | cons a xs =>
    obtain ⟨ze,zc⟩ := FrontListPrefix.choose_spec b (fun i => -(d i))
      (fun i => RatHeight.neg_fits (hd i)) ExecPrepare.code ExecPrepare.code_inj a xs
    obtain ⟨hm,lo⟩ := ExecSelect.argmin_spec (fun i => -(d i)) ExecPrepare.code ExecPrepare.code_inj _ hne
    refine ⟨?_,Nat.add_le_add_right (zc.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) 1⟩
    simp only [radius,ze]
    exact le_antisymm (le_sup' d hm) (sup'_le hne d (fun i hi => neg_le_neg_iff.mp (lo i hi)))

def allowance (m n b c : ℕ) :=
  let D := gridSize m
  m*BinaryCopy.charge m b+FrontListGrid.charge m D+
    n*(D*FrontListPrefix.stepCost c (m*D))+n*(D*FrontListPrefix.cmpCost c+1)

structure Tables (m n D : ℕ) (A : Finset (Slot m D)) (S : Fin n → Finset (Slot m D)) (R : Fin n → ℚ)
    (B : ℕ) where
  live : List (Slot m D)
  near : Vector (Work (List (Slot m D))) n
  radii : Vector (Work ℚ) n
  cells : ℕ
  live_nodup : live.Nodup
  live_mem : ∀ i,i∈live ↔ i∈A
  near_nodup : ∀ j,(near.get j).value.Nodup
  near_mem : ∀ j i,i∈(near.get j).value ↔ i∈S j
  radius_eq : ∀ j,(radii.get j).value=R j
  limited : cells ≤ B

abbrev Result (p : RationalProblem.Instance m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) (B : ℕ) :=
  let P := prepare p v hv hm hn
  Tables m n (gridSize m) P.A P.S P.R B

private theorem sumBound {k : ℕ} (f : Fin k → ℕ) (C : ℕ) (h : ∀ i,f i ≤ C) : ∑ i,f i ≤ k*C := by
  simpa using Finset.sum_le_sum (s:=univ) (fun i _ => h i)

def build (p : RationalProblem.Instance m n) (hm : 0 < m) (hn : 0 < n)
    (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v) (b c : ℕ)
    (hy : ∀ i,Fits (v (.inl i)) b) (hd : ∀ j i,Fits (p.d j i) c) : Result p v hv hm hn (allowance m n b c) := by
  let D := gridSize m
  let P := prepare p v hv hm hn
  let Z := Vector.ofFn (fun i : Fin m => BinaryCopy.run m b (v (.inl i)) (hy i))
  let z := fun i : Fin m => (Z.get i).value
  have zs (i) : z i=((PreparingMeter.copies p v).get i).value ∧ (Z.get i).ticks ≤ BinaryCopy.charge m b := by
    simpa [Z,z,Vector.get_eq_getElem] using BinaryCopy.run_spec p hm v hv i (hy i)
  have hz : ∀ i,z i ≤ D := fun i => (zs i).1.le.trans (PreparingMeter.copies_le p v hv hm i)
  let A := FrontListGrid.active (D:=D) z
  obtain ⟨an,am,ac⟩ := FrontListGrid.active_spec z hz
  have ae : A.value.toFinset=P.A := by
    have e : z=(fun i => ((PreparingMeter.copies p v).get i).value) := funext (fun i => (zs i).1)
    have he : (BoundaryPrepare.active z hz).value=P.A := by
      simpa only [e] using PreparingMeter.active_eq p v hv hm hn
    rw [←he,(BoundaryPrepare.active_profile z hz).1]
    ext i; exact List.mem_toFinset.trans (am i)
  have hK := FrontListGrid.length_bound (D:=D) z
  let S := Vector.ofFn (fun j : Fin n => FrontListPrefix.gather c (fun i : Slot m D => p.d j i.1)
    (fun i => hd j i.1) ExecPrepare.code D A.value)
  have srow (j) : (S.get j).value.toFinset=P.S j ∧ (S.get j).value.Nodup ∧
      (S.get j).ticks ≤ D*FrontListPrefix.stepCost c (m*D) := by
    obtain ⟨hs,hN,_,hc⟩ := FrontListPrefix.prefix_spec c (fun i : Slot m D => p.d j i.1)
      (fun i => hd j i.1) ExecPrepare.code ExecPrepare.code_inj (m*D) D A.value hK
    have er := BoundaryPrepare.prepared_row p v hv hm hn j
    change P.S j=_ at er
    have he := hs.trans (by rw [ae,←er])
    simpa only [S,Vector.get_eq_getElem,Vector.getElem_ofFn] using And.intro he (And.intro hN hc)
  have slen (j) : (S.get j).value.length=D :=
    (List.toFinset_card_of_nodup (srow j).2.1).symm.trans ((congrArg Finset.card (srow j).1).trans (P.sizes j))
  let R := Vector.ofFn (fun j : Fin n => radius c (fun i : Slot m D => p.d j i.1) (fun i => hd j i.1) (S.get j).value)
  have rad (j) : (R.get j).value=P.R j ∧ (R.get j).ticks ≤ D*FrontListPrefix.cmpCost c+1 := by
    have hne : (S.get j).value.toFinset.Nonempty := Finset.card_pos.mp (by rw [(srow j).1,P.sizes]; exact grid_pos hm)
    obtain ⟨he,hc⟩ := radius_spec c (fun i : Slot m D => p.d j i.1) (fun i => hd j i.1) (S.get j).value hne
    rw [slen j] at hc
    have hp : (P.S j).Nonempty := (srow j).1 ▸ hne
    have er := PreparingMeter.radius_eq p v hv hm hn j hp
    change P.R j=_ at er
    have e : (radius c (fun i : Slot m D => p.d j i.1) (fun i => hd j i.1) (S.get j).value).value=P.R j := by
      rw [he,er]; simp only [(srow j).1]; rfl
    simpa only [R,Vector.get_eq_getElem,Vector.getElem_ofFn] using And.intro e hc
  let cells := (∑ i,(Z.get i).ticks)+A.ticks+(∑ j,(S.get j).ticks)+(∑ j,(R.get j).ticks)
  refine ⟨A.value,S,R,cells,an,fun i => ?_,fun j => (srow j).2.1,fun j i => ?_,fun j => (rad j).1,?_⟩
  · rw [←ae,List.mem_toFinset]
  · rw [←(srow j).1,List.mem_toFinset]
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (sumBound _ _ (fun i => (zs i).2)) ac.le) (sumBound _ _ (fun j => (srow j).2.2)))
      (sumBound _ _ (fun j => (rad j).2))

def asPrepared {p : RationalProblem.Instance m n} {v : LPMatrix.Var m n → ℚ} {hv : LPMatrix.feasible v}
    {hm : 0 < m} {hn : 0 < n} {B : ℕ} (r : Result p v hv hm hn B) : Prepared p v := by
  let P := prepare p v hv hm hn
  let A := present r.live r.live_nodup
  let S := fun j => present (r.near.get j).value (r.near_nodup j)
  let R := fun j => (r.radii.get j).value
  have ha : A=P.A := Finset.ext (r.live_mem)
  have hs : S=P.S := funext (fun j => Finset.ext (r.near_mem j))
  have hr : R=P.R := funext r.radius_eq
  exact ⟨A,S,R,by rw [ha]; exact P.count,by rw [hs,ha]; exact P.subset,
    by rw [hs]; exact P.sizes,by rw [hs,hr]; exact P.near,by rw [hr]; exact P.radius_nonneg,
    by rw [hr,hs]; exact P.radius_sum,by rw [ha]; exact P.opening,by rw [hs]; exact P.connection⟩

theorem asPrepared_eq {p : RationalProblem.Instance m n} {v : LPMatrix.Var m n → ℚ} {hv : LPMatrix.feasible v}
    {hm : 0 < m} {hn : 0 < n} {B : ℕ} (r : Result p v hv hm hn B) :
    asPrepared r=prepare p v hv hm hn :=
  PreparingMeter.fields _ _ (Finset.ext r.live_mem) (funext (fun j => Finset.ext (r.near_mem j))) (funext r.radius_eq)

end UFL.FrontListPrepare
