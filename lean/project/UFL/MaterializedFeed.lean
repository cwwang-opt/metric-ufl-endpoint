import UFL.CentralColumns

/-! The stored graph used by the actual pivot/bit controller obtains its
    rational coefficients from the relabeled, reconstructed circuit. -/
namespace UFL.MaterializedFeed
open UFL.ScoreBits UFL.RatHeight UFL.RationalRun UFL.RunCache UFL.ScalarProgram UFL.PhaseSupplier
open UFL.ClockBundle UFL.ClockBits UFL.ClockCoefficients UFL.Precision UFL.RunHeights

def run [LinearOrder I] (u : ℕ) (g P : ℚ) (d : Fin m → ℚ) (tag : I → Fin m) (own xs : List I) (Δ : ℕ) (i : I)
    (hu : 1 ≤ u) (hg : Fits g u) (hp : Fits P u) (hd : ∀ i, Fits (d i) u) : CompiledColumn.Receipt :=
  let dist := fun x ↦ d (tag x)
  let sel := ColocatedCost.select u dist own xs Δ i
  let e := (CentralColumns.materialize g P d tag xs sel.chosen i).1
  have he : e=CompiledColumn.program g P dist xs sel.chosen i := (CentralColumns.materialized _ _ _ _ _ _ _).1
  let H := CompiledColumn.lengthBound xs.length*(u+1)
  have leaves : Leaves u e := he.symm ▸ CompiledColumn.program_leaves _ _ _ _ _ _ _ hu hg hp (fun x ↦ hd (tag x))
  have sizeOK : size e*(u+1) ≤ H := by rw [he]; exact Nat.mul_le_mul_right _ (CompiledColumn.program_size _ _ _ _ _ _)
  let ans := execute u H e leaves sizeOK
  ⟨ans.value,sel.binary+ans.cells,sel.visits⟩

private theorem exec_congr {e f : Expr} (he : e=f) (u H : ℕ) (a : Leaves u e) (b : Leaves u f)
    (c : size e*(u+1) ≤ H) (d : size f*(u+1) ≤ H) :
    (execute u H e a c).value=(execute u H f b d).value ∧ (execute u H e a c).cells=(execute u H f b d).cells := by
  subst f
  exact ⟨rfl,rfl⟩

theorem run_eq [LinearOrder I] (u : ℕ) (g P : ℚ) (d : Fin m → ℚ) (tag : I → Fin m) (own xs : List I) (Δ : ℕ) (i : I)
    (hu : 1 ≤ u) (hg : Fits g u) (hp : Fits P u) (hd : ∀ i, Fits (d i) u) :
    run u g P d tag own xs Δ i hu hg hp hd=CompiledColumn.run u g P (fun x ↦ d (tag x)) own xs Δ i hu hg hp (fun x ↦ hd (tag x)) := by
  let sel := ColocatedCost.select u (fun x ↦ d (tag x)) own xs Δ i
  have he := (CentralColumns.materialized g P d tag xs sel.chosen i).1
  apply congrArg₂ (fun a b ↦ CompiledColumn.Receipt.mk a (sel.binary+b) sel.visits)
  · exact (exec_congr he u _ _ _ _ _).1
  · exact (exec_congr he u _ _ _ _ _).2

def cell (t : State m J Δ) (D : Fin m → Fin m → ℚ) (g P : ℚ) (u : ℕ) (hg : Fits g u)
    (hP : Fits P u) (hD : ∀ a b, Fits (D a b) u) (hu : 1 ≤ u) (h i : Fin t.active.card) :
    PhysicalColumn.Entry (cachedQ t D g P h i) (m*Δ) u :=
  letI := slotOrder m Δ
  let idx := sortedIndex t
  let xs := (List.finRange t.active.card).map idx
  let tag := fun x : t.active ↦ x.val.1
  let own := xs.filter (fun x ↦ decide (tag x=tag (idx i)))
  let d := D (tag (idx i))
  let alt := run u g P d tag own xs Δ (idx h) hu hg hP (hD _)
  let old := PhysicalColumn.cell t D g P u hg hP hD hu h i
  have same := run_eq u g P d tag own xs Δ (idx h) hu hg hP (hD _)
  have eqv : alt.marginal=old.value := congrArg CompiledColumn.Receipt.marginal same
  have eqb : alt.binary=old.binary := congrArg CompiledColumn.Receipt.binary same
  have eqt : alt.visits=old.visits := congrArg CompiledColumn.Receipt.visits same
  ⟨alt.marginal,alt.binary,alt.visits,eqv.trans old.same,eqb.trans_le old.binary_le,eqt.trans_le old.visits_le⟩

set_option maxHeartbeats 700000 in
@[noinline] def build (t : State m J Δ) (D : Fin m → Fin m → ℚ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n T r b W : ℕ) (hr : r+1 ≤ T) (hg : Fits g b) (hs : Fits s b)
    (hR : ∀ j, Fits (R j) b) (hD : ∀ f k, Fits (D f k) (2*b+1))
    (hspec : Bounded (cachedData t D d w R g s n r T) W) :
    BinaryRounding.Supplied (cachedData t D d w R g s n r T) W (binaryBudget (m*Δ) J n T b) (visitBudget (m*Δ) J) := by
  let M := m*Δ
  let u := inputWidth n T M b
  let q := ClockBundle.build n T r M b s hs hr
  have hu : 1 ≤ u := by unfold u inputWidth; omega
  have hraw : b ≤ u := by unfold u inputWidth; omega
  have hc := clock_fits n r b s hs
  have hc' := fits_mono hc (Nat.mul_le_mul_right (seriesBits n b) (show r ≤ T by omega))
  obtain ⟨hb,hk,hp⟩ := coeffs_fits n (T*seriesBits n b) _ hc'
  have hcoeff : coeffBits n (T*seriesBits n b) ≤ u := by unfold u inputWidth; omega
  have hDisc : Fits ((1-s)^(T-(r+1))) u := fits_mono (pow_fits (sub_fits fits_one hs) _) (by
    have hh := Nat.mul_le_mul_right (b+1) (Nat.sub_le T (r+1)); unfold u inputWidth; simp only [Nat.zero_add]; omega)
  obtain ⟨qK,qB,qP,qnK,qnB,qd⟩ := q.correct
  have hPk : Fits q.P u := by rw [qP]; exact fits_mono hp hcoeff
  have hK : Fits q.nowK u := by rw [qK]; exact fits_mono hk hcoeff
  have hB : Fits q.nowB u := by rw [qB]; exact fits_mono hb hcoeff
  have hDis : Fits q.discount u := by rw [qd]; exact hDisc
  have hCount (j : Fin J) : Fits ((t.tracked j).card:ℚ) u :=
    nat_fits _ _ ((RunCounts.tracked_cap t j).trans ((show M ≤ u by unfold u inputWidth; omega).trans
      (Nat.le_of_lt Nat.lt_two_pow_self)))
  have h5 : Fits (5:ℚ) u := fits_mono (by unfold Fits; decide +kernel : Fits (5:ℚ) 3) (by unfold u inputWidth; omega)
  let srow (j : Fin J) := prepRow q u g (R j) (t.tracked j).card hK hB (fits_mono hg hraw) (hCount j)
      (fits_mono (hR j) hraw) hDis h5
  have rs (j : Fin J) := prep_spec q u g (R j) (t.tracked j).card hK hB (fits_mono hg hraw) (hCount j)
      (fits_mono (hR j) hraw) hDis h5
  let mk (i h : Fin t.active.card) := cell t D g q.P u (fits_mono hg hraw) hPk
    (fun a b' ↦ fits_mono (hD a b') (by unfold u inputWidth; omega)) hu h i
  exact assemble t D d w R g s n T r b W q srow rs mk hspec

end UFL.MaterializedFeed
