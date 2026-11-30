import UFL.StageBudget
import UFL.RunCounts

/-! Binary heights for `RationalRun.data` on the actual successive states.
    In particular no previous high-precision score is fed back as a backup. -/

namespace UFL.RunHeights

open Finset UFL.Controller UFL.RationalRun UFL.DeRand UFL.ScoreBits UFL.RatHeight
open UFL.TaperHeight UFL.ClockBits UFL.ClockCoefficients UFL.NumericSchedule UFL.Precision
open UFL.MetricFeatures UFL.RunCounts

private theorem min_fits (x y : ℚ) (b : ℕ) (hx : Fits x b) (hy : Fits y b) : Fits (min x y) b := by
  rcases le_total x y with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem pair_fits (d : Fin J → Fin m → ℚ) (b : ℕ) (hd : ∀ j i, Fits (d j i) b) (a c : Fin m) :
    Fits (pairDistance d a c) (2*b+1) := by
  have h : pairDistance d a c ∈ pairValues d a c := Finset.max'_mem _ _
  rcases Finset.mem_insert.mp h with he | he
  · rw [he]; exact zero_b _
  · obtain ⟨j,_,he⟩ := Finset.mem_image.mp he
    rw [←he]
    have hs : Fits (d j a-d j c) (2*b+1) := by simpa [two_mul] using sub_fits (hd j a) (hd j c)
    rcases le_total 0 (d j a-d j c) with hz | hz
    · rwa [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz]; exact neg_fits hs

theorem advance_caps (t : State m J Δ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n r T b : ℕ) (h : ∀ j, Fits (t.cap j) b) (hd : ∀ j i, Fits (d j i) b) :
    ∀ j, Fits ((advance t (data t d w R g s n r T)).cap j) b := by
  intro j
  let p := data t d w R g s n r T
  change Fits ((advance t p).cap j) b
  cases hz : p.choose.1 with
  | none => simpa [advance,hz] using h j
  | some i =>
    simp only [advance,hz,table_apply,Data.newCap]
    exact min_fits _ _ _ (h j) (hd j _)

theorem run_caps (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n T b : ℕ) (init : State m J Δ) (hi : ∀ j, Fits (init.cap j) b)
    (hd : ∀ j i, Fits (d j i) b) (r : ℕ) :
    ∀ j, Fits ((run d w R g s n T init r).cap j) b := by
  induction r with
  | zero => exact hi
  | succ r ih => exact advance_caps _ d w R g s n r T b ih hd

theorem start_run_caps (A : Finset (Slot m Δ)) (S : Fin J → Finset (Slot m Δ))
    (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ) (g s : ℚ) (n T b r : ℕ)
    (hR : ∀ j, Fits (R j) b) (hd : ∀ j i, Fits (d j i) b) :
    ∀ j, Fits ((run d w R g s n T (start A S R) r).cap j) (3+b) := by
  have h5 : Fits (5:ℚ) 3 := by unfold Fits; decide
  apply run_caps
  · intro j; simpa [start] using mul_fits h5 (hR j)
  · exact fun j i ↦ fits_mono (hd j i) (by omega)

def clkBits (U T b : ℕ) := coeffBits (degree U T) (T*seriesBits (degree U T) b)
def initialBits (U T b M : ℕ) := 2*clkBits U T b+2*b+M+T*(b+1)+10
def fieldBits (U T b M : ℕ) := initialBits U T b M + marginalBits M (initialBits U T b M)+1

theorem marginal_mono (N M b : ℕ) (h : N ≤ M) : marginalBits N b ≤ marginalBits M b := by
  unfold marginalBits candidateBits breakBits
  gcongr

theorem graph_fits (t : State m J Δ) (d : Fin J → Fin m → ℚ) (g P : ℚ) (b k : ℕ)
    (hg : Fits g k) (hP : Fits P k) (hd : ∀ j i, Fits (d j i) b) (hk : 2*b+1 ≤ k)
    (h i : t.active) : Fits (probabilities t d g P h i) (marginalBits (m*Δ) k) := by
  let _ := slotOrder m Δ
  let D := fun a : t.active ↦ pairDistance d i.val.1 a.val.1
  have hc := (output_fits g P D (group t i) Δ k hg hP
    (fun a ↦ fits_mono (pair_fits d b hd _ _) hk)).2 h
  apply fits_mono hc
  simp only [Fintype.card_coe]
  exact marginal_mono _ _ _ (active_cap t)

structure Bounded (p : Data N J) (u : ℕ) : Prop where
  g : Fits p.g u
  s : Fits p.s u
  fee : ∀ i, Fits (p.fee i) u
  d : ∀ j i, Fits (p.d j i) u
  cap : ∀ j, Fits (p.cap j) u
  retain : ∀ j, Fits (p.retain j) u
  K : Fits p.intercept u
  B : Fits p.slope u
  tail : ∀ j, Fits (p.tail j) u
  q : ∀ h i, Fits (p.q h i) u

theorem data_bounded (t : State m J Δ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (U T r b : ℕ) (hr : r+1 ≤ T) (hg : Fits g b) (hs : Fits s b)
    (hd : ∀ j i, Fits (d j i) b) (hw : ∀ i, Fits (w i) b) (hR : ∀ j, Fits (R j) b)
    (hcap : ∀ j, Fits (t.cap j) (3+b)) :
    Bounded (data t d w R g s (degree U T) r T) (fieldBits U T b (m*Δ)) := by
  let u := fieldBits U T b (m*Δ)
  let k := initialBits U T b (m*Δ)
  let C := clkBits U T b
  have hk : k ≤ u := by unfold u fieldBits k; omega
  have hb : b ≤ k := by unfold k initialBits; omega
  have hC : C ≤ k := by unfold k initialBits C; omega
  have curr := schedule_fits U T r b s hs (by omega)
  have next := schedule_fits U T (r+1) b s hs hr
  let n := degree U T
  let c := clockRat n r s
  let cn := clockRat n (r+1) s
  change Fits (slope n c) C ∧ Fits (intercept n c) C ∧ Fits (taper n c) C at curr
  change Fits (slope n cn) C ∧ Fits (intercept n cn) C ∧ Fits (taper n cn) C at next
  have hb' := hb.trans hk
  have hC' := hC.trans hk
  refine ⟨fits_mono hg hb',fits_mono hs hb',fun i ↦ fits_mono (hw _) hb',
    fun j i ↦ fits_mono (hd j _) hb',fun j ↦ fits_mono (hcap j) ?_,?_,fits_mono next.2.1 hC',
    fits_mono next.1 hC',?_,?_⟩
  · apply Nat.le_trans _ hk; unfold k initialBits; omega
  · intro j
    have card := tracked_cap t j
    have hnum := nat_fits _ (m*Δ) (card.trans (Nat.le_of_lt Nat.lt_two_pow_self))
    have hv := add_fits curr.2.1 (mul_fits curr.1 (mul_fits hg hnum))
    apply fits_mono hv (Nat.le_trans _ hk)
    unfold k initialBits C; omega
  · intro j
    have h5 : Fits (5:ℚ) 3 := by unfold Fits; decide
    have hh := mul_fits (mul_fits h5 (hR j)) (pow_fits (sub_fits fits_one hs) (T-(r+1)))
    have hle := Nat.mul_le_mul_right (b+1) (Nat.sub_le T (r+1))
    apply fits_mono hh (Nat.le_trans _ hk)
    simp only [Nat.zero_add]; unfold k initialBits; omega
  · intro h i
    have hq := graph_fits t d g (taper n c) b k (fits_mono hg hb) (fits_mono curr.2.2 hC) hd
      (by unfold k initialBits; omega) (enumerate t h) (enumerate t i)
    exact fits_mono hq (by unfold fieldBits k; omega)

def scoreBits (M J u : ℕ) :=
  let b := 2*u+1
  b + M*(2*b+1)+1 + J*(rowBits M b+1)+1

theorem score_fits (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M)
    (z : Option (Fin N)) (v : Vector N) (hv : ∀ i, Fits (v i) (2*u+1)) :
    Fits ((p.source z).value v) (scoreBits M J u) := by
  let b := 2*u+1
  have hu : u ≤ b := by unfold b; omega
  have hf : Fits (p.baseFee z) b := by
    cases z with | none => exact zero_b _ | some i => exact fits_mono (hp.fee i) hu
  have hw : ∀ t ∈ p.fees, Fits t.2 b := by
    intro t ht; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact fits_mono (mul_fits hp.g (hp.fee i)) (by unfold b; omega)
  have hrows : ∀ r ∈ p.rows z, SizedRow r M b := by
    intro r hr; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    refine ⟨(sites_length p z j).trans hN,?_,fits_mono hp.K hu,fits_mono hp.B hu,?_,fits_mono (hp.tail j) hu⟩
    · intro c hc; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      exact ⟨fits_mono hp.g hu,fits_mono (mul_fits hp.g (hp.d j i)) (by unfold b; omega)⟩
    · cases z with
      | none => exact fits_mono (hp.cap j) hu
      | some i => exact fits_mono (min_fits _ _ _ (hp.cap j) (hp.d j i)) hu
  have h := stage_fits (p.baseFee z) p.fees (p.rows z) v M b hf hw hrows hv
  apply fits_mono h
  simp only [Data.fees,Data.rows,List.length_map,List.length_finRange,scoreBits]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_right (2*b+1) hN) b) _) _) _

theorem remaining_fits (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) :
    ∀ i, Fits (p.remaining z i) (2*u+1) := by
  intro i
  cases z with
  | none => exact one_b _
  | some h => exact fits_mono (sub_fits fits_one (hp.q h i)) (by omega)

theorem prefix_score (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M)
    (z : Option (Fin N)) (ks : List (Fin N)) (i : Fin N) (v : Bool) :
    let G := (p.source z).value
    let pv := greedyBy G ks (p.remaining z)
    Fits (G (setAt pv i (bitVal v))) (scoreBits M J u) := by
  apply score_fits p u M hp hN z
  exact set_fits _ i v _ (UFL.StageBudget.conditional_vector_fits _ _ _ _ (remaining_fits p u hp z))

end UFL.RunHeights
