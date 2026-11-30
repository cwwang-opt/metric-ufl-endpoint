import UFL.ClockBundle
import UFL.PhysicalColumn

/-! Concrete clock, tail, retained rows and marginal matrix passed to the
    physically bit-evaluated controller. -/
namespace UFL.PhaseSupplier
open UFL.Controller UFL.RationalRun UFL.RunCache UFL.RunHeights UFL.ScoreBits UFL.RatHeight
open UFL.BinaryDecisions UFL.RationalSetupCost UFL.ClockBundle UFL.ClockBits UFL.ClockCoefficients
open UFL.Precision Finset

def smallFee (u : ℕ) := 3*RationalWork.allowance (7*(u+1)+1)

def small (term : Scalar) (u : ℕ) (hh : ScoreOperands.Leaves u term.tree) : Result term.value (smallFee u) :=
  let ans := RationalTreeCost.execute (7*(u+1)) term.tree (scalar_height term u hh)
  ⟨ans.value,ans.cells,(scalar_execution term u hh).1,(scalar_execution term u hh).2⟩

def binaryBudget (M J n T b : ℕ) :=
  let u := inputWidth n T M b
  8*callBudget n T u+J*(2*smallFee u)+M*(M*PhysicalColumn.binaryBudget M u)

def visitBudget (M J : ℕ) := M*(M*PhysicalColumn.visitBudget M)+J*(M*M+M*M+M)

structure Track (N : ℕ) where
  selected : Finset (Fin N)
  visits : ℕ

def ordered [LinearOrder α] (s : Finset α) := s.sort (· ≤ ·)

theorem ordered_val [LinearOrder α] (s : Finset α) : ((ordered s):Multiset α)=s.val := s.sort_eq _

@[simp] theorem mem_ordered [LinearOrder α] (s : Finset α) (x : α) : x ∈ ordered s ↔ x ∈ s := by simp [ordered]

@[simp] theorem ordered_length [LinearOrder α] (s : Finset α) : (ordered s).length=s.card := by simp [ordered]

@[noinline] def readTrack (test : _root_.Vector (Bool × ℕ) N) (oldLength : ℕ) : Track N :=
  ⟨univ.filter (fun i ↦ test[i.val].1),oldLength^2+(∑ i : Fin N, test[i.val].2)+N⟩

@[noinline] def track (t : State m J Δ) (j : Fin J) : Track t.active.card :=
  letI := slotOrder m Δ
  let idx := sortedIndex t
  let old := ordered (t.tracked j)
  let test := _root_.Vector.ofFn (fun i : Fin t.active.card ↦ SlotKernels.probe (idx i).val old)
  readTrack test old.length

theorem track_spec (t : State m J Δ) (j : Fin J) :
    (track t j).selected=univ.filter (fun i ↦ (sortedIndex t i).val ∈ t.tracked j) ∧
      (track t j).visits ≤ (m*Δ)^2+(m*Δ)*(m*Δ)+m*Δ := by
  letI := slotOrder m Δ
  let ls := fun a ↦ ordered (t.tracked a)
  have hr (a : Fin J) : ((ls a):Multiset (Slot m Δ))=(t.tracked a).val := ordered_val _
  have hsum : (∑ i : Fin t.active.card, (SlotKernels.probe (sortedIndex t i).val (ls j)).2) ≤ t.active.card*(m*Δ) := by
    calc
      _ ≤ ∑ _i : Fin t.active.card, m*Δ := Finset.sum_le_sum fun i _ ↦ (PhysicalCollections.track_cell t ls hr j i).2
      _ = _ := by simp
  have hn := RunCounts.active_cap t
  have ho : (ls j).length ≤ m*Δ := by simpa [ls] using RunCounts.tracked_cap t j
  constructor
  · ext i; simp [track,readTrack,SlotKernels.probe_spec]
  · simpa only [track,readTrack,Vector.getElem_ofFn] using Nat.add_le_add
      (Nat.add_le_add (Nat.pow_le_pow_left ho 2) (hsum.trans (Nat.mul_le_mul_right _ hn))) hn

structure ScalarPair where
  retain : ℚ
  tail : ℚ
  binary : ℕ

def prepRow (q : Bundle n T r M b s) (u : ℕ) (g R : ℚ) (count : ℕ)
    (hk : Fits q.nowK u) (hb : Fits q.nowB u) (hg : Fits g u) (hc : Fits (count:ℚ) u)
    (hR : Fits R u) (hD : Fits q.discount u) (h5 : Fits (5:ℚ) u) : ScalarPair :=
  let a := small (.retain q.nowK q.nowB g count) u ⟨hk,hb,hg,hc⟩
  let d := small (.tail R q.discount) u ⟨⟨h5,hR⟩,hD⟩
  ⟨a.value,d.value,a.cells+d.cells⟩

theorem prep_spec (q : Bundle n T r M b s) (u : ℕ) (g R : ℚ) (count : ℕ)
    (hk : Fits q.nowK u) (hb : Fits q.nowB u) (hg : Fits g u) (hc : Fits (count:ℚ) u)
    (hR : Fits R u) (hD : Fits q.discount u) (h5 : Fits (5:ℚ) u) :
    let row := prepRow q u g R count hk hb hg hc hR hD h5
    row.retain=q.nowK+q.nowB*(g*count) ∧ row.tail=5*R*q.discount ∧ row.binary ≤ 2*smallFee u := by
  let a := small (.retain q.nowK q.nowB g count) u ⟨hk,hb,hg,hc⟩
  let d := small (.tail R q.discount) u ⟨⟨h5,hR⟩,hD⟩
  dsimp only [prepRow]
  exact ⟨a.correct,d.correct,by rw [two_mul]; exact Nat.add_le_add a.limited d.limited⟩

structure Cell where
  q : ℚ
  binary : ℕ
  visits : ℕ

structure Backing (N J : ℕ) where
  g : ℚ
  step : ℚ
  fees : _root_.Vector ℚ N
  distances : _root_.Vector (_root_.Vector ℚ N) J
  caps : _root_.Vector ℚ J
  tracks : _root_.Vector (Track N) J
  customers : _root_.Vector ScalarPair J
  nextK : ℚ
  nextB : ℚ
  graph : _root_.Vector (_root_.Vector Cell N) N

/-- The curried getters receive only an already materialized record. -/
@[noinline] def Backing.view (x : Backing N J) : Data N J where
  g := x.g
  s := x.step
  fee i := x.fees[i.val]
  d j i := x.distances[j.val][i.val]
  cap j := x.caps[j.val]
  track j := x.tracks[j.val].selected
  retain j := x.customers[j.val].retain
  tail j := x.customers[j.val].tail
  intercept := x.nextK
  slope := x.nextB
  q h i := x.graph[i.val][h.val].q

@[noinline] def Backing.usage (x : Backing N J) : ℕ × ℕ :=
  ((∑ j : Fin J, x.customers[j.val].binary)+(∑ i : Fin N, ∑ h : Fin N, x.graph[i.val][h.val].binary),
    (∑ i : Fin N, ∑ h : Fin N, x.graph[i.val][h.val].visits)+(∑ j : Fin J, x.tracks[j.val].visits))

set_option maxHeartbeats 400000 in
@[noinline] def assemble (t : State m J Δ) (D : Fin m → Fin m → ℚ) (d : Fin J → Fin m → ℚ)
    (w : Fin m → ℚ) (R : Fin J → ℚ) (g s : ℚ) (n T r b W : ℕ) (q : Bundle n T r (m*Δ) b s)
    (srow : Fin J → ScalarPair)
    (rs : ∀ j, (srow j).retain=q.nowK+q.nowB*(g*(t.tracked j).card) ∧
      (srow j).tail=5*R j*q.discount ∧ (srow j).binary ≤ 2*smallFee (inputWidth n T (m*Δ) b))
    (mk : ∀ i h : Fin t.active.card, PhysicalColumn.Entry (cachedQ t D g q.P h i) (m*Δ) (inputWidth n T (m*Δ) b))
    (hspec : Bounded (cachedData t D d w R g s n r T) W) :
    BinaryRounding.Supplied (cachedData t D d w R g s n r T) W (binaryBudget (m*Δ) J n T b) (visitBudget (m*Δ) J) := by
  let M := m*Δ
  let u := inputWidth n T M b
  have hm : t.active.card ≤ M := RunCounts.active_cap t
  obtain ⟨qK,qB,qP,qnK,qnB,qd⟩ := q.correct
  let rows := _root_.Vector.ofFn srow
  let trks := _root_.Vector.ofFn (track t)
  let cells := _root_.Vector.ofFn (fun i ↦ _root_.Vector.ofFn (fun h ↦ let a := mk i h; Cell.mk a.value a.binary a.visits))
  let idx := sortedIndex t
  let store : Backing t.active.card J := ⟨g,s,_root_.Vector.ofFn (fun i ↦ w (idx i).val.1),
    _root_.Vector.ofFn (fun j ↦ _root_.Vector.ofFn (fun i ↦ d j (idx i).val.1)),_root_.Vector.ofFn t.cap,
    trks,rows,q.nextK,q.nextB,cells⟩
  let p := store.view
  have trk : (fun j : Fin J ↦ trks[j.val].selected)=(fun j ↦ univ.filter (fun i ↦ (idx i).val ∈ t.tracked j)) := by
    funext j; simpa only [trks,Vector.getElem_ofFn,idx] using (track_spec t j).1
  have rt : (fun j : Fin J ↦ rows[j.val].retain)=(fun j ↦ intercept n (clockRat n r s)+
      ClockCoefficients.slope n (clockRat n r s)*(g*(t.tracked j).card)) := by
    funext j; simpa only [rows,Vector.getElem_ofFn,qK,qB] using (rs j).1
  have tl : (fun j : Fin J ↦ rows[j.val].tail)=(fun j ↦ 5*R j*(1-s)^(T-(r+1))) := by
    funext j; simpa only [rows,Vector.getElem_ofFn,qd] using (rs j).2.1
  have qq : (fun h i : Fin t.active.card ↦ cells[i.val][h.val].q)=cachedQ t D g (taper n (clockRat n r s)) := by
    funext h i; simp only [cells,Vector.getElem_ofFn]; exact (mk i h).same.trans (by rw [qP])
  have he : p=cachedData t D d w R g s n r T := by
    simp only [p,store,Backing.view,cachedData,table_eq,Vector.getElem_ofFn,trk,rt,tl,qq,qnK,qnB]; rfl
  let rowCells := ∑ j : Fin J, rows[j.val].binary
  let rowVisits := ∑ j : Fin J, trks[j.val].visits
  let graphCells := ∑ i : Fin t.active.card, ∑ h : Fin t.active.card, cells[i.val][h.val].binary
  let graphVisits := ∑ i : Fin t.active.card, ∑ h : Fin t.active.card, cells[i.val][h.val].visits
  have rowsb : rowCells ≤ J*(2*smallFee u) := by
    calc
      _ ≤ ∑ _j : Fin J, 2*smallFee u := Finset.sum_le_sum fun j _ ↦ by simpa [rows] using (rs j).2.2
      _ = _ := by simp
  have rowsv : rowVisits ≤ J*(M*M+M*M+M) := by
    calc
      _ ≤ ∑ _j : Fin J, (M*M+M*M+M) := Finset.sum_le_sum fun j _ ↦ by simpa [trks,M,sq] using (track_spec t j).2
      _ = _ := by simp
  have sumBound (f : Fin t.active.card → Fin t.active.card → ℕ) (K : ℕ) (hf : ∀ i h, f i h ≤ K) :
      (∑ i, ∑ h, f i h) ≤ M*(M*K) := by
    calc
      _ ≤ ∑ _i : Fin t.active.card, ∑ _h : Fin t.active.card, K := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun h _ ↦ hf i h
      _ = t.active.card*(t.active.card*K) := by simp
      _ ≤ _ := Nat.mul_le_mul hm (Nat.mul_le_mul_right K hm)
  have gb : graphCells ≤ M*(M*PhysicalColumn.binaryBudget M u) := sumBound _ _ (fun i h ↦ by simpa [cells] using (mk i h).binary_le)
  have gv : graphVisits ≤ M*(M*PhysicalColumn.visitBudget M) := sumBound _ _ (fun i h ↦ by simpa [cells] using (mk i h).visits_le)
  let usage := store.usage
  exact ⟨p,q.cells+usage.1,usage.2,he,by rw [he]; exact hspec,
    by change q.cells+(rowCells+graphCells) ≤ _; simpa only [binaryBudget,Nat.add_assoc] using Nat.add_le_add q.limited (Nat.add_le_add rowsb gb),
    Nat.add_le_add gv rowsv⟩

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
  let mk (i h : Fin t.active.card) := PhysicalColumn.cell t D g q.P u (fits_mono hg hraw) hPk
    (fun a b' ↦ fits_mono (hD a b') (by unfold u inputWidth; omega)) hu h i
  exact assemble t D d w R g s n T r b W q srow rs mk hspec

end UFL.PhaseSupplier
