import UFL.BinaryCopy
import UFL.BinaryFrontScan

namespace UFL.BinaryPreparing
open Finset UFL.BoundaryMeter UFL.ScoreBits UFL.ExecPipeline
variable {m n : ℕ}

def allowance (m n b c : ℕ) :=
  let D := gridSize m
  let L := RationalWork.allowance (c+1)+1
  m*BinaryCopy.charge m b + m*D + n*(D*((m*D)*L))+n*(D*L+1)

private theorem finiteBound {k : ℕ} (f : Fin k → ℕ) (B : ℕ) (h : ∀ i,f i≤B) : ∑ i,f i≤k*B := by
  simpa using Finset.sum_le_sum (s:=univ) (fun i _ => h i)

def build (p : RationalProblem.Instance m n) (hm : 0 < m) (hn : 0 < n)
    (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v) (b c : ℕ)
    (hy : ∀ i,Fits (v (.inl i)) b) (hd : ∀ j i,Fits (p.d j i) c) :
    BinaryDecisions.Result (prepare p v hv hm hn) (allowance m n b c) := by
  let D := gridSize m
  let L := RationalWork.allowance (c+1)+1
  let P := prepare p v hv hm hn
  let Z := Vector.ofFn (fun i : Fin m => BinaryCopy.run m b (v (.inl i)) (hy i))
  let z := fun i : Fin m => (Z.get i).value
  have zspec (i) : z i=((PreparingMeter.copies p v).get i).value ∧
      (Z.get i).ticks≤BinaryCopy.charge m b := by
    simpa [z,Z,Vector.get_eq_getElem] using BinaryCopy.run_spec p hm v hv i (hy i)
  have hle : ∀ i,z i≤D := fun i => (zspec i).1.le.trans (PreparingMeter.copies_le p v hv hm i)
  let A := BoundaryPrepare.active z hle
  have hA : A.value=P.A := by
    have e : z=(fun i => ((PreparingMeter.copies p v).get i).value) := funext (fun i => (zspec i).1)
    simpa only [A,e] using PreparingMeter.active_eq p v hv hm hn
  let S := Vector.ofFn (fun j : Fin n => prefixRun (BinaryFrontScan.choose c
    (fun i : Fin m × Fin D => p.d j i.1) (fun i => hd j i.1) ExecPrepare.code ExecPrepare.code_inj) D A.value)
  have srow (j) : (S.get j).value=P.S j ∧ (S.get j).ticks≤D*((m*D)*L) := by
    obtain ⟨he,hc⟩ := BinaryFrontScan.prefix_spec c (fun i : Fin m × Fin D => p.d j i.1)
      (fun i => hd j i.1) ExecPrepare.code ExecPrepare.code_inj D A.value
    have hcap : A.value.card ≤ m*D := by rw [hA]; simpa using P.card_bound
    have vrow := BoundaryPrepare.prepared_row p v hv hm hn j
    change P.S j=_ at vrow
    refine ⟨?_,?_⟩
    · simpa only [S,Vector.get_eq_getElem,Vector.getElem_ofFn] using he.trans (by rw [hA,vrow])
    · simpa only [S,Vector.get_eq_getElem,Vector.getElem_ofFn] using
        hc.trans (Nat.mul_le_mul_left D (Nat.mul_le_mul_right L hcap))
  have pos (j : Fin n) : (S.get j).value.Nonempty := by
    rw [←Finset.card_pos,(srow j).1,P.sizes]; exact grid_pos hm
  let far := fun j : Fin n => BinaryFrontScan.choose c (fun i : Fin m × Fin D => -(p.d j i.1))
    (fun i => RatHeight.neg_fits (hd j i.1)) ExecPrepare.code ExecPrepare.code_inj (S.get j).value (pos j)
  let R := Vector.ofFn (fun j : Fin n => (⟨p.d j (far j).value.1,(far j).ticks+1⟩ : Work ℚ))
  have rrow (j) : (R.get j).value=P.R j ∧ (R.get j).ticks≤D*L+1 := by
    obtain ⟨he,hc⟩ := BinaryFrontScan.choose_spec c (fun i : Fin m × Fin D => -(p.d j i.1))
      (fun i => RatHeight.neg_fits (hd j i.1)) ExecPrepare.code ExecPrepare.code_inj (S.get j).value (pos j)
    change (far j).value=_ at he
    change (far j).ticks≤(S.get j).value.card*L at hc
    have rad := PreparingMeter.radius_spec (fun i : Fin m × Fin D => p.d j i.1) (S.get j).value (pos j)
    have ch := BoundaryRanks.choose_eq (fun i : Fin m × Fin D => -(p.d j i.1)) ExecPrepare.code
      ExecPrepare.code_inj (S.get j).value (pos j)
    have hrad : p.d j (far j).value.1=(S.get j).value.sup' (pos j) (fun i => p.d j i.1) := by
      simpa only [PreparingMeter.radius,he,ch] using rad.1
    have hpos : (P.S j).Nonempty := (srow j).1 ▸ pos j
    have er := PreparingMeter.radius_eq p v hv hm hn j hpos
    change P.R j=_ at er
    have ce : (S.get j).value.card=D := (congrArg Finset.card (srow j).1).trans (P.sizes j)
    rw [ce] at hc
    refine ⟨?_,?_⟩
    · have getR : (R.get j).value=p.d j (far j).value.1 := by simp [R,Vector.get_eq_getElem]
      rw [getR,hrad]
      simp only [(srow j).1]
      exact er.symm
    · simpa only [R,Vector.get_eq_getElem,Vector.getElem_ofFn] using Nat.add_le_add_right hc 1
  let rows := fun j => (S.get j).value
  let radii := fun j => (R.get j).value
  have hs : rows=P.S := funext (fun j => (srow j).1)
  have hr : radii=P.R := funext (fun j => (rrow j).1)
  let Q : Prepared p v := ⟨A.value,rows,radii,by rw [hA]; exact P.count,by rw [hs,hA]; exact P.subset,
    by rw [hs]; exact P.sizes,by rw [hs,hr]; exact P.near,by rw [hr]; exact P.radius_nonneg,
    by rw [hr,hs]; exact P.radius_sum,by rw [hA]; exact P.opening,by rw [hs]; exact P.connection⟩
  let cells := (∑ i,(Z.get i).ticks)+A.ticks+(∑ j,(S.get j).ticks)+(∑ j,(R.get j).ticks)
  refine ⟨Q,cells,PreparingMeter.fields _ _ hA hs hr,?_⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (finiteBound _ _ (fun i => (zspec i).2)) (BoundaryPrepare.active_profile z hle).2)
    (finiteBound _ _ (fun j => (srow j).2))) (finiteBound _ _ (fun j => (rrow j).2))

theorem prepare_spec (p : RationalProblem.Instance m n) (hm : 0 < m) (hn : 0 < n)
    (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v) (b c : ℕ)
    (hy : ∀ i,Fits (v (.inl i)) b) (hd : ∀ j i,Fits (p.d j i) c) :
    let r := build p hm hn v hv b c hy hd
    r.value=prepare p v hv hm hn ∧ r.cells≤allowance m n b c :=
  ⟨(build p hm hn v hv b c hy hd).correct,(build p hm hn v hv b c hy hd).limited⟩

end UFL.BinaryPreparing
