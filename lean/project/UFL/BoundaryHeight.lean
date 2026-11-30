import UFL.ExecPipeline
import UFL.RatHeight

/-! Finite binary heights for every rational type of comparison at the executable boundary. -/

namespace UFL.BoundaryHeight
open Finset UFL.ScoreBits UFL.RatHeight UFL.RationalProblem
open scoped BigOperators

variable {m n : ℕ}

theorem near_fits (d : Fin n → Fin m → ℚ) (s : SetGreedy.State m) (j : Fin n) (b : ℕ)
    (h : ∀ i,Fits (d j i) b) : Fits (GreedyRat.near d s j) b := by
  obtain ⟨i,hi,hmin⟩ := s.sites.exists_min_image (d j) s.nonempty
  have he : GreedyRat.near d s j = d j i :=
    le_antisymm (inf'_le _ hi) (le_inf' s.nonempty _ hmin)
  rw [he]; exact h i

theorem clipped_fits (d : Fin n → Fin m → ℚ) (s : SetGreedy.State m) (j : Fin n) (i : Fin m) (b : ℕ)
    (h : ∀ i,Fits (d j i) b) : Fits (max (GreedyRat.near d s j-d j i) 0) (b+b+1) := by
  rcases le_total (GreedyRat.near d s j-d j i) 0 with hh | hh
  · rw [max_eq_right hh]; exact zero_b _
  · rw [max_eq_left hh]; exact sub_fits (near_fits d s j b h) (h i)

theorem score_fits (d : Fin n → Fin m → ℚ) (w : Fin m → ℚ) (s : SetGreedy.State m) (i : Fin m) (b : ℕ)
    (hd : ∀ j i,Fits (d j i) b) (hw : ∀ i,Fits (w i) b) :
    Fits (GreedyRat.score d w s i) (n*(b+b+1+1)+b) := by
  have hh := sum_fits univ (fun j ↦ max (GreedyRat.near d s j-d j i) 0) _
    (fun j _ ↦ clipped_fits d s j i b (hd j))
  simpa only [GreedyRat.score,card_univ,Fintype.card_fin] using div_fits hh (hw i)

theorem state_fits (p : Instance m n) (s : SetGreedy.State m) (b : ℕ)
    (hd : ∀ j i,Fits (p.d j i) b) (hw : ∀ i,Fits (p.fee i) b) :
    Fits (ExecPipeline.stateCost p s) (m*(b+1)+n*(b+1)+1) := by
  have hp := sum_fits s.sites p.fee b (fun i _ ↦ hw i)
  have hc : s.sites.card ≤ m := by simpa using s.sites.card_le_univ
  have hf := fits_mono hp (Nat.mul_le_mul_right (b+1) hc)
  have hh := sum_fits univ (fun j ↦ GreedyRat.near p.d s j) b (fun j _ ↦ near_fits p.d s j b (hd j))
  simpa only [ExecPipeline.stateCost,card_univ,Fintype.card_fin] using add_fits hf hh

theorem scale_fits (K k : ℕ) (hk : k∈ScaleGrid.candidates K) :
    Fits (ScaleGrid.factor K k) (3*ScaleGrid.denom K+3*ScaleGrid.denom K) := by
  have hh := (Finset.mem_Icc.mp hk).2
  let h := 3*ScaleGrid.denom K
  have hpow : h ≤ 2^h := Nat.le_of_lt Nat.lt_two_pow_self
  have hden : ScaleGrid.denom K ≤ h := by dsimp [h]; omega
  exact div_fits (nat_fits k h (hh.trans hpow)) (nat_fits _ h (hden.trans hpow))

theorem scaled_fee_fits (K k : ℕ) (hk : k∈ScaleGrid.candidates K) (f : ℚ) (b : ℕ) (hf : Fits f b) :
    Fits (ScaleGrid.factor K k*f) (3*ScaleGrid.denom K+3*ScaleGrid.denom K+b) :=
  mul_fits (scale_fits K k hk) hf

theorem trim_fits (u τ : ℚ) (y : Fin m → ℚ) (i : Fin m) (b : ℕ)
    (hu : Fits u b) (hy : Fits (y i) b) : Fits (Prepare.trim u τ y i) (b+(0+b+1)) := by
  by_cases h : τ ≤ y i
  · simp only [Prepare.trim,h,if_pos,Grid.inflated]
    rcases le_total 1 (y i/(1-u)) with hh | hh
    · rw [min_eq_left hh]; exact one_b _
    · rw [min_eq_right hh]; exact div_fits hy (sub_fits fits_one hu)
  · simp only [Prepare.trim,h,if_neg]; exact zero_b _

theorem snapped_operand_fits (u τ : ℚ) (y : Fin m → ℚ) (i : Fin m) (b D c : ℕ)
    (hu : Fits u b) (hy : Fits (y i) b) (hD : D ≤ 2^c) :
    Fits (Prepare.trim u τ y i*(D:ℚ)) (b+(0+b+1)+c) :=
  mul_fits (trim_fits u τ y i b hu hy) (nat_fits D c hD)

theorem radius_fits {I : Type*} (d : I → ℚ) (A : Finset I) (hA : A.Nonempty) (b : ℕ)
    (h : ∀ i∈A,Fits (d i) b) : Fits (A.sup' hA d) b := by
  obtain ⟨i,hi,hh⟩ := A.exists_max_image d hA
  have eq : A.sup' hA d = d i := le_antisymm (sup'_le hA _ hh) (le_sup' d hi)
  rw [eq]; exact h i hi

theorem cached_radius {D : ℕ} {u : ℚ} {y : Fin m → ℚ} {x d : Fin n → Fin m → ℚ}
    (P : Prepare.Data D u y x d) (j : Fin n) : (ExecPrepCache.cached P).R j = P.R j := by
  simp [ExecPrepCache.cached,ExecPrepCache.view,ExecPrepCache.freeze,Vector.get_eq_getElem]

theorem prepare_radius_fits (p : Instance m n) (v : LPMatrix.Var m n → ℚ) (hv : LPMatrix.feasible v)
    (hm : 0 < m) (hn : 0 < n) (b : ℕ) (hd : ∀ j i,Fits (p.d j i) b) (j : Fin n) :
    Fits ((ExecPipeline.prepare p v hv hm hn).R j) b := by
  let h := PrepParams.parameters m hm
  let D := ExecPipeline.gridSize m
  let u := ExecPipeline.eps m
  let P := ExecPrepare.build hn D u (u/m) (fun i ↦ v (.inl i)) (fun k i ↦ v (.inr (k,i))) p.d
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    (fun i ↦ hv.1 _) hv.2.1 (fun k i ↦ hv.1 _) hv.2.2.1 p.d0 hv.2.2.2
  have hp : ExecPipeline.prepare p v hv hm hn = ExecPrepCache.cached P := by
    unfold ExecPipeline.prepare
    generalize PrepParams.parameters m hm = parameters
    rcases parameters with ⟨hD,h0,h1,ht,hb,hg,hs,hms⟩
    rfl
  rw [hp,cached_radius]
  have hnS : (P.S j).Nonempty := card_pos.mp (lt_of_lt_of_eq h.1 (P.sizes j).symm)
  change Fits ((P.S j).sup' hnS (fun i ↦ p.d j i.1)) b
  exact radius_fits _ _ _ b (fun i _ ↦ hd j i.1)

theorem cross_operands {a c : ℚ} {b e : ℕ} (ha : Fits a b) (hc : Fits c e) :
    (a.num*(c.den:ℤ)).natAbs ≤ 2^(b+e) ∧ (c.num*(a.den:ℤ)).natAbs ≤ 2^(b+e) := by
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.pow_add]
  exact ⟨Nat.mul_le_mul ha.1 hc.2,by simpa only [Nat.mul_comm (2^e) (2^b)] using Nat.mul_le_mul hc.1 ha.2⟩

end UFL.BoundaryHeight
