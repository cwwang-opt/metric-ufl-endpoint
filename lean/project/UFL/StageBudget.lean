import UFL.ClockBits
import UFL.TaperScan
import UFL.StepCounts

/-! Substitute the physical per-copy costs, scheduled clock and shared column
    marginals in the bit bound for a full fast stage. -/

namespace UFL.StageBudget

open UFL.DeRand UFL.ScoreBits UFL.ClockBits UFL.RatHeight UFL.TaperHeight UFL.TaperScan
open UFL.Precision UFL.ClockCoefficients UFL.NumericSchedule

structure Client (M : ℕ) where
  radius : ℚ
  backups : List ℚ
  eligible : List (Fin M)
  dist : Fin M → ℚ

def backup (radius : ℚ) : List ℚ → ℚ
  | [] => 5*radius
  | x :: ds => min x (backup radius ds)

def clientRow (g s K B : ℚ) (t : ℕ) (j : Client M) : AlignedRow M :=
  ⟨K,B,backup j.radius j.backups,5*j.radius*(1-s)^t,
    j.eligible.map (fun i ↦ ⟨i,g,g*j.dist i⟩)⟩

def firstBits (U T b : ℕ) := 2*b + coeffBits (degree U T) (T*seriesBits (degree U T) b) + T*(b+1)+8
def inputBits (U T b M : ℕ) := firstBits U T b + marginalBits M (firstBits U T b)+1
def outputBits (U T b M J : ℕ) :=
  let k := inputBits U T b M
  k + M*(2*k+1)+1 + J*(rowBits M k+1)+1

private theorem backup_fits (r : ℚ) (ds : List ℚ) (b : ℕ) (hr : Fits r b)
    (hd : ∀ d ∈ ds, Fits d b) : Fits (backup r ds) (3+b) := by
  induction ds with
  | nil =>
    have h5 : Fits (5:ℚ) 3 := by unfold Fits; decide
    exact mul_fits h5 hr
  | cons a ds ih =>
    have ht := ih (fun d h ↦ hd d (List.mem_cons_of_mem _ h))
    have ha := hd a (by simp)
    unfold backup
    rcases le_total a (backup r ds) with h | h
    · rw [min_eq_left h]; exact fits_mono ha (by omega)
    · rwa [min_eq_right h]

def Small (j : Client M) (b : ℕ) : Prop := Fits j.radius b ∧
  (∀ d ∈ j.backups, Fits d b) ∧ (∀ i, Fits (j.dist i) b) ∧ j.eligible.length ≤ M

private theorem concrete_row (g s K B : ℚ) (t T U b : ℕ) (j : Client M)
    (hg : Fits g b) (hs : Fits s b) (ht : t ≤ T) (hj : Small j b)
    (hK : Fits K (coeffBits (degree U T) (T*seriesBits (degree U T) b)))
    (hB : Fits B (coeffBits (degree U T) (T*seriesBits (degree U T) b))) :
    SizedRow (clientRow g s K B t j) M (inputBits U T b M) := by
  let k := inputBits U T b M
  obtain ⟨hR,hcap,hd,hcount⟩ := hj
  have ub : b ≤ k := by unfold k inputBits firstBits; omega
  have hclock : coeffBits (degree U T) (T*seriesBits (degree U T) b) ≤ k := by
    unfold k inputBits firstBits; omega
  have h5 : Fits (5:ℚ) 3 := by unfold Fits; decide
  refine ⟨?_,?_,fits_mono hK hclock,fits_mono hB hclock,?_,?_⟩
  · simpa [clientRow] using hcount
  · intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨fits_mono hg ub,fits_mono (mul_fits hg (hd i)) (by unfold inputBits firstBits; omega)⟩
  · exact fits_mono (backup_fits _ _ _ hR hcap) (by unfold inputBits firstBits; omega)
  · have hc := mul_fits (mul_fits h5 hR) (pow_fits (sub_fits fits_one hs) t)
    have hle := Nat.mul_le_mul_right (b+1) ht
    apply fits_mono hc
    simp only [Nat.zero_add] at *
    unfold inputBits firstBits; omega

def survivalRow (g P : ℚ) (ds : Fin M → Fin M → ℚ) (own : Fin M → Finset (Fin M))
    (Δ : ℕ) (pivot i : Fin M) : ℚ :=
  1-(radiusAndColumn g P (ds i) (own i) Δ (List.finRange M)).2 pivot

theorem survival_fits (g P : ℚ) (ds : Fin M → Fin M → ℚ) (own : Fin M → Finset (Fin M))
    (Δ U T b : ℕ) (hg : Fits g b) (hd : ∀ i h, Fits (ds i h) b)
    (hP : Fits P (coeffBits (degree U T) (T*seriesBits (degree U T) b)))
    (pivot i : Fin M) : Fits (survivalRow g P ds own Δ pivot i) (inputBits U T b M) := by
  let k := firstBits U T b
  have hb : b ≤ k := by unfold k firstBits; omega
  have hc : Fits P k := fits_mono hP (by unfold k firstBits; omega)
  have hm := (output_fits g P (ds i) (own i) Δ k (fits_mono hg hb) hc
    (fun h ↦ fits_mono (hd i h) hb)).2 pivot
  simp only [Fintype.card_fin] at hm
  unfold survivalRow
  rw [column_eq _ _ _ _ _ _ (fun j ↦ List.mem_finRange j)]
  apply fits_mono (sub_fits fits_one hm)
  unfold inputBits; dsimp only [k]; omega

/-- `eligible` can be any previously chosen virtual cutoff or survivor subset.
    Both current and next coefficient times may be chosen independently up to T. -/
theorem concrete_score (g s fee : ℚ) (weights : Fin M → ℚ) (clients : List (Client M))
    (ds : Fin M → Fin M → ℚ) (own : Fin M → Finset (Fin M)) (pivot : Fin M)
    (Δ U T current next t b : ℕ) (hg : Fits g b) (hs : Fits s b) (hf : Fits fee b)
    (hw : ∀ i, Fits (weights i) b) (hclients : ∀ j ∈ clients, Small j b)
    (hd : ∀ i h, Fits (ds i h) b) (hr : current ≤ T) (hn : next ≤ T) (ht : t ≤ T) :
    let n := degree U T
    let c := clockRat n current s
    let cn := clockRat n next s
    let rows := clients.map (clientRow g s (intercept n cn) (slope n cn) t)
    let fees := (List.finRange M).map (fun i ↦ (i,g*weights i))
    let v := survivalRow g (taper n c) ds own Δ pivot
    Fits (fastStage fee fees rows v) (outputBits U T b M clients.length) := by
  dsimp only
  have h₁ := schedule_fits U T current b s hs hr
  have h₂ := schedule_fits U T next b s hs hn
  let k := inputBits U T b M
  have hb : b ≤ k := by unfold k inputBits firstBits; omega
  have hf₂ : ∀ w ∈ (List.finRange M).map (fun i ↦ (i,g*weights i)), Fits w.2 k := by
    intro w h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    apply fits_mono (mul_fits hg (hw i)); unfold k inputBits firstBits; omega
  have hc := stage_fits fee _ _ _ M k (fits_mono hf hb) hf₂ (by
    intro r h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact concrete_row g s _ _ t T U b j hg hs ht (hclients j hj) h₂.2.1 h₂.1)
    (fun i ↦ survival_fits g _ ds own Δ U T b hg hd h₁.2.2 pivot i)
  simpa [k,outputBits] using hc

/-- Cost bound for one virtual retention comparison `(K+B*y)*d_i < d_h`.
    The eligible count has at most M bits (a deliberately generous bound). -/
theorem retention_operand (g d K B : ℚ) (k M b C : ℕ) (hk : k ≤ M)
    (hg : Fits g b) (hd : Fits d b) (hK : Fits K C) (hB : Fits B C) :
    Fits ((K+B*(g*(k:ℚ)))*d) (2*C+2*b+M+1) := by
  have hc := nat_fits k M (Nat.le_trans hk (Nat.le_of_lt Nat.lt_two_pow_self))
  apply fits_mono (mul_fits (add_fits hK (mul_fits hB (mul_fits hg hc))) hd)
  omega

/-- The eligible site list in `clientRow` may be generated with this virtual
    cutoff. The count records rational comparisons; membership uses site IDs. -/
def retained (g K B : ℚ) (d : Fin M → ℚ) (pivot : Fin M) (ids : List (Fin M)) :
    List (Fin M) × ℕ :=
  if pivot ∈ ids then
    let a := K+B*(g*ids.length)
    (ids.filter (fun i ↦ decide (a*d i < d pivot)),ids.length)
  else (ids,0)

theorem retained_spec (g K B : ℚ) (d : Fin M → ℚ) (pivot i : Fin M) (ids : List (Fin M)) :
    (i ∈ (retained g K B d pivot ids).1 ↔
      i ∈ ids ∧ (pivot ∉ ids ∨ (K+B*(g*ids.length))*d i < d pivot)) ∧
    (retained g K B d pivot ids).1.length ≤ ids.length ∧
    (retained g K B d pivot ids).2 ≤ ids.length := by
  by_cases h : pivot ∈ ids
  · simp [retained,h,List.length_filter_le]
  · simp [retained,h]

/-- Every prefix produced by the actual adaptive chooser has the same marginal
    height budget. This applies as well when testing either unchosen next bit. -/
theorem conditional_vector_fits (G : Vector M → ℚ) (ks : List (Fin M)) (p : Vector M)
    (b : ℕ) (hp : ∀ i, Fits (p i) b) : ∀ i, Fits (greedyBy G ks p i) b := by
  induction ks generalizing p with
  | nil => exact hp
  | cons k ks ih => exact ih _ (set_fits p k _ b hp)

/-- Sum the exact number of positive-radius search trials over all M targets.
    The index ranges have cardinal M at every target, including colocations. -/
theorem all_column_trials (g P : ℚ) (ds : Fin M → Fin M → ℚ) :
    (∑ i : Fin M, (trials g P (ds i) (List.finRange M)).length) =
      M*((2*M+2)+(2*M+2)^2) := by simp [visits]

end UFL.StageBudget
