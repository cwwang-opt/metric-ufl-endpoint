import UFL.BoundaryPrepare
import UFL.BoundaryHeight

namespace UFL.PreparingMeter
open Finset UFL.ExecPipeline UFL.BoundaryMeter UFL.RationalProblem
variable {m n : ℕ}

private theorem tab_get {k : ℕ} {V : Type*} (f : Fin k → V) (i : Fin k) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

def copies (p : Instance m n) (v : LPMatrix.Var m n → ℚ) :=
  Vector.ofFn (BoundaryPrepare.copyCount (gridSize m) (eps m) (eps m/m) (fun i => v (.inl i)))

theorem copies_eq (p : Instance m n) (v : LPMatrix.Var m n → ℚ) (i : Fin m) :
    ((copies p v).get i).value=Prepare.copies (gridSize m) (eps m) (eps m/m) (fun i => v (.inl i)) i := by
  simpa only [copies,tab_get] using (BoundaryPrepare.copy_profile
    (gridSize m) (eps m) (eps m/m) (fun i => v (.inl i)) i).1

theorem copies_le (p : Instance m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (i : Fin m) : ((copies p v).get i).value ≤ gridSize m := by
  rw [copies_eq]
  obtain ⟨hD,h0,h1,ht,_,hg,_,_⟩ := PrepParams.parameters m hm
  exact (Prepare.slot_bounds _ _ _ _ hD h0 h1 ht (fun i => hv.1 _) hv.2.1 hg i).1

theorem active_eq (p : Instance m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) :
    (BoundaryPrepare.active (fun i => ((copies p v).get i).value) (copies_le p v hv hm)).value=
      (prepare p v hv hm hn).A := by
  rw [(BoundaryPrepare.active_profile ..).1]
  have he : (fun i => ((copies p v).get i).value)=Prepare.copies (gridSize m) (eps m) (eps m/m)
      (fun i => v (.inl i)) := funext (copies_eq p v)
  simp only [he]
  unfold prepare
  generalize PrepParams.parameters m hm = parameters
  rcases parameters with ⟨hD,h0,h1,ht,hb,hg,hs,hms⟩
  rfl

def radius {D : ℕ} (d : Fin m × Fin D → ℚ) (A : Finset (Fin m × Fin D)) (ha : A.Nonempty) :=
  let a := BoundaryRanks.choose (fun i => -(d i)) ExecPrepare.code ExecPrepare.code_inj A ha
  (⟨d a.value,a.ticks+1⟩ : Work ℚ)

theorem radius_spec {D : ℕ} (d : Fin m × Fin D → ℚ) (A : Finset (Fin m × Fin D)) (ha : A.Nonempty) :
    (radius d A ha).value=A.sup' ha d ∧ (radius d A ha).ticks=2*A.card+1 := by
  refine ⟨?_,by simp only [radius,BoundaryRanks.choose_ticks]⟩
  simp only [radius,BoundaryRanks.choose_eq]
  obtain ⟨ha',hl⟩ := ExecSelect.argmin_spec (fun i => -(d i)) ExecPrepare.code ExecPrepare.code_inj A ha
  exact le_antisymm (le_sup' d ha') (sup'_le ha d (fun i hi => neg_le_neg_iff.mp (hl i hi)))

theorem radius_eq (p : Instance m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) (j : Fin n) (h : ((prepare p v hv hm hn).S j).Nonempty) :
    (prepare p v hv hm hn).R j=((prepare p v hv hm hn).S j).sup' h (fun i => p.d j i.1) := by
  unfold prepare at *
  generalize PrepParams.parameters m hm = parameters at *
  rcases parameters with ⟨hD,h0,h1,ht,hb,hg,hs,hms⟩
  simp only [BoundaryHeight.cached_radius,BoundaryPrepare.cached_rows]
  rfl

theorem fields {p : Instance m n} {v : LPMatrix.Var m n → ℚ} (P Q : Prepared p v)
    (ha : P.A=Q.A) (hs : P.S=Q.S) (hr : P.R=Q.R) : P=Q := by
  cases P; cases Q; cases ha; cases hs; cases hr; rfl

structure Stored (m n D : ℕ) where
  A : Finset (Fin m × Fin D)
  S : Vector (Work (Finset (Fin m × Fin D))) n
  R : Vector (Work ℚ) n
  ticks : ℕ

def build (p : Instance m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v) (hm : 0 < m) (hn : 0 < n) :
    Stored m n (gridSize m) :=
  let z := copies p v
  let A := BoundaryPrepare.active (fun i => (z.get i).value) (copies_le p v hv hm)
  let S := Vector.ofFn (fun j => prefixRun (BoundaryRepeated.rankSearch (fun a => p.d j a.1)
    ExecPrepare.code ExecPrepare.code_inj) (gridSize m) A.value)
  have hA : A.value = (prepare p v hv hm hn).A := active_eq p v hv hm hn
  have hs j : (S.get j).value=(prepare p v hv hm hn).S j := by
    simp only [S,tab_get,hA]
    exact (BoundaryPrepare.nearest_row_profile p v hv hm hn j).1
  have hpos j : (S.get j).value.Nonempty := by
    rw [hs,←Finset.card_pos,(prepare p v hv hm hn).sizes]
    exact grid_pos hm
  let R := Vector.ofFn (fun j => radius (fun i => p.d j i.1) (S.get j).value (hpos j))
  ⟨A.value,S,R,(∑ i,(z.get i).ticks)+A.ticks+(∑ j,(S.get j).ticks)+∑ j,(R.get j).ticks⟩

def allowance (m n D : ℕ) := m*2+m*D+n*(D*((m*D)*(2*(m*D)+2)))+n*(2*D+1)

theorem stored_spec (p : Instance m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) :
    let x := build p v hv hm hn
    let P := prepare p v hv hm hn
    x.A=P.A ∧ (∀ j,(x.S.get j).value=P.S j) ∧ (∀ j,(x.R.get j).value=P.R j) ∧
      x.ticks ≤ allowance m n (gridSize m) := by
  let P := prepare p v hv hm hn
  let D := gridSize m
  let x := build p v hv hm hn
  have ha : x.A=P.A := active_eq p v hv hm hn
  have sr (j : Fin n) : (x.S.get j).value=P.S j ∧ (x.S.get j).ticks ≤ D*((m*D)*(2*(m*D)+2)) := by
    simpa only [x,build,tab_get,active_eq p v hv hm hn] using
      BoundaryPrepare.nearest_row_profile p v hv hm hn j
  have rr (j : Fin n) : (x.R.get j).value=P.R j ∧ (x.R.get j).ticks=2*D+1 := by
    have hpos : (x.S.get j).value.Nonempty := card_pos.mp (by rw [(sr j).1,P.sizes]; exact grid_pos hm)
    have heval : x.R.get j = radius (fun i => p.d j i.1) (x.S.get j).value hpos := by
      simp only [x,build,tab_get]
    rw [heval]
    obtain ⟨he,ht⟩ := radius_spec (fun i => p.d j i.1) (x.S.get j).value hpos
    refine ⟨he.trans ?_,ht.trans (by rw [(sr j).1,P.sizes])⟩
    simp only [(sr j).1]
    exact (radius_eq p v hv hm hn j _).symm
  refine ⟨ha,fun j => (sr j).1,fun j => (rr j).1,?_⟩
  have sum_bound {k : ℕ} (f : Fin k → ℕ) (v : ℕ) (h : ∀ i,f i ≤ v) : ∑ i,f i ≤ k*v := by
    simpa using (sum_le_sum (s:=univ) (fun i _ => h i))
  have hz := sum_bound (fun i => ((copies p v).get i).ticks) 2 (fun i => by
    simpa only [copies,tab_get] using
      (BoundaryPrepare.copy_profile D (eps m) (eps m/m) (fun i => v (.inl i)) i).2)
  have hA := (BoundaryPrepare.active_profile _ (copies_le p v hv hm)).2
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hz hA)
    (sum_bound _ _ (fun j => (sr j).2))) (sum_bound _ _ (fun j => (rr j).2.le))

/-- Only the three computed arrays supply data. The semantic reference appears in erased proofs. -/
def prepareWork (p : Instance m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v) (hm : 0 < m) (hn : 0 < n) :
    Work (Prepared p v) :=
  let x := build p v hv hm hn
  let P := prepare p v hv hm hn
  let S := fun j => (x.S.get j).value
  let R := fun j => (x.R.get j).value
  have hh := stored_spec p v hv hm hn
  have ha : x.A=P.A := hh.1
  have hs : S=P.S := funext hh.2.1
  have hr : R=P.R := funext hh.2.2.1
  ⟨⟨x.A,S,R,by rw [ha]; exact P.count,by rw [hs,ha]; exact P.subset,
    by rw [hs]; exact P.sizes,by rw [hs,hr]; exact P.near,by rw [hr]; exact P.radius_nonneg,
    by rw [hr,hs]; exact P.radius_sum,by rw [ha]; exact P.opening,by rw [hs]; exact P.connection⟩,x.ticks⟩

theorem prepare_spec (p : Instance m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) : (prepareWork p v hv hm hn).value=prepare p v hv hm hn ∧
    (prepareWork p v hv hm hn).ticks ≤ allowance m n (gridSize m) := by
  obtain ⟨ha,hs,hr,hw⟩ := stored_spec p v hv hm hn
  exact ⟨fields _ _ ha (funext hs) (funext hr),hw⟩

#print axioms prepare_spec

end UFL.PreparingMeter
