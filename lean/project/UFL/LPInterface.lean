import UFL.Prepare
import UFL.PrepParams
import UFL.ScheduleReal
import UFL.SetGreedy

/-! # From arbitrary rational feasible LP rows to the UFL endpoint

This module states the geometric finite-step conclusion as an explicit interface. The
separate module LPBridge supplies it with the actual single-pivot theorem. -/

open Finset
open scoped BigOperators

namespace UFL.LPInterface
noncomputable section

variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X]

structure Input (m n : ℕ) (X : Type*) [PseudoMetricSpace X] where
  fee : Fin m → ℚ
  y : Fin m → ℚ
  x : Fin n → Fin m → ℚ
  d : Fin n → Fin m → ℚ
  loc : Fin m → X
  cli : Fin n → X
  metric : ∀ j i, dist (cli j) (loc i) = (d j i : ℝ)
  fee0 : ∀ i, 0 ≤ fee i
  d0 : ∀ j i, 0 ≤ d j i
  y0 : ∀ i, 0 ≤ y i
  y1 : ∀ i, y i ≤ 1
  x0 : ∀ j i, 0 ≤ x j i
  xy : ∀ j i, x j i ≤ y i
  row : ∀ j, ∑ i, x j i = 1

def openLP (p : Input m n X) : ℚ := ∑ i, p.fee i * p.y i
def connLP (p : Input m n X) : ℚ := ∑ j, ∑ i, p.x j i * p.d j i

/-- This spells out the conclusion and hypotheses of GridRounding.from_grid, with cardinal
    masses and finite sums unfolded. The geometry is fixed while prices and slot sets vary. -/
def GridOracle (loc : Fin m → X) (cli : Fin n → X) : Prop :=
  ∀ (Δ : ℕ) (A : Finset (Fin m × Fin Δ)) (S : Fin n → Finset (Fin m × Fin Δ))
    (w : Fin m → ℝ) (R : Fin n → ℝ) (g s : ℝ) (T : ℕ),
    0 < g → g*(Δ:ℝ)=1 → 0 ≤ s → s ≤ 1 → (m:ℝ)*s ≤ 1 →
    1 ≤ g*A.card → (∀ j, S j ⊆ A) → (∀ j, g*(S j).card=1) →
    (∀ j i, i ∈ S j → dist (cli j) (loc i.1) ≤ R j) → (∀ j, 0 ≤ R j) →
    (∀ i, 0 ≤ w i) →
    (∀ j, R j ≤ Δ * ∑ i ∈ S j, g*dist (cli j) (loc i.1)) →
    ∃ O : Finset (Fin m), ∃ f : Fin n → Fin m, (∀ j, f j ∈ O) ∧
      (∑ i ∈ O, w i) + (∑ j, dist (cli j) (loc (f j))) ≤
      (∑ i ∈ A, g*w i.1) + ((1+2/Real.exp 1)+5*Δ*(1-s)^T+
        T*(s*g+(6+4*(m:ℝ))*s^2)) * ∑ j, ∑ i ∈ S j, g*dist (cli j) (loc i.1)

/-- Convert the actual opened set and assignment into a scalar weak-seed certificate.
    The trajectory may be either ideal or computed with rational arithmetic, provided its
    physical output meets the same initial weighted-cost budget. -/
theorem weak_of_seed_cost (p : Input m n X) (w : Fin m → ℚ) (hw : ∀ i, 0 ≤ w i)
    (D : ℕ) (u : ℚ) (P : Prepare.Data D u p.y p.x p.d)
    (huu : 0 ≤ (u:ℝ)) (husmall : (u:ℝ) ≤ 1/10)
    (heta : 10*(u:ℝ) = (1/1000)/((m+1:ℕ):ℝ))
    (O : Finset (Fin m)) (hnO : O.Nonempty) (f : Fin n → Fin m) (hmO : ∀ j, f j ∈ O)
    (hrun : (∑ i ∈ O,(w i:ℝ)) + (∑ j,dist (p.cli j) (p.loc (f j))) ≤
      (∑ i ∈ P.A,(1/(D:ℝ))*(w i.1:ℝ)) + (1+2/Real.exp 1+(u:ℝ)/8)*
        ∑ j, ∑ i ∈ P.S j,(1/(D:ℝ))*dist (p.cli j) (p.loc i.1)) :
    SetGreedy.openedCost (fun i ↦ (w i:ℝ)) ⟨O,hnO⟩ +
      (∑ j,SetGreedy.near (fun j i ↦ (p.d j i:ℝ)) ⟨O,hnO⟩ j) ≤
      (1+(1/1000)/((m+1:ℕ):ℝ)) * ((∑ i, w i * p.y i : ℚ):ℝ) +
      ((1+2/Real.exp 1)+(1/1000)/((m+1:ℕ):ℝ)) * (connLP p:ℝ) := by
  classical
  let seed : SetGreedy.State m := ⟨O,hnO⟩
  let g : ℝ := 1/D
  let alpha : ℝ := 1+2/Real.exp 1
  let V := fun j ↦ ∑ i ∈ P.S j,g*dist (p.cli j) (p.loc i.1)
  have hserved : (∑ j, SetGreedy.near (fun j i ↦ (p.d j i:ℝ)) seed j) ≤
      ∑ j, dist (p.cli j) (p.loc (f j)) := by
    apply sum_le_sum
    intro j _
    rw [p.metric]
    exact Finset.inf'_le (fun i ↦ (p.d j i:ℝ)) (hmO j)
  let W : ℚ := ∑ i, w i * p.y i
  let C := connLP p
  have hW : 0 ≤ (W:ℝ) := by exact_mod_cast sum_nonneg (fun i _ ↦ mul_nonneg (hw i) (p.y0 i))
  have hC : 0 ≤ (C:ℝ) := by
    change (0:ℝ) ≤ ((∑ j, ∑ i, p.x j i*p.d j i : ℚ):ℝ)
    exact_mod_cast sum_nonneg (fun j _ ↦ sum_nonneg (fun i _ ↦ mul_nonneg (p.x0 j i) (p.d0 j i)))
  have hopen : (∑ a ∈ P.A,g*(w a.1:ℝ)) ≤ ((1+(u:ℝ))/(1-(u:ℝ))) * (W:ℝ) := by
    dsimp only [g,W]
    have h := Rat.cast_mono (K:=ℝ) (P.opening w hw)
    push_cast at h ⊢
    exact h
  have hconn (j) : V j ≤ ((∑ i, p.x j i*p.d j i : ℚ):ℝ)/(1-(u:ℝ)) := by
    dsimp only [V,g]
    simp_rw [p.metric]
    have h := Rat.cast_mono (K:=ℝ) (P.connection j)
    push_cast at h ⊢
    exact h
  have hconnall : (∑ j,V j) ≤ (C:ℝ)/(1-(u:ℝ)) := by
    have hh := sum_le_sum (s:=univ) (fun j _ ↦ hconn j)
    simpa only [←sum_div,C,connLP,Rat.cast_sum] using hh
  have halpha : alpha ≤ 2 := by
    have he := Real.exp_one_gt_two.le
    have he1 := (div_le_one (Real.exp_pos 1)).2 he
    dsimp only [alpha]; linarith
  have ha : 0 ≤ alpha + (u:ℝ)/8 := add_nonneg
    (add_nonneg zero_le_one (div_nonneg (by norm_num) (Real.exp_pos 1).le))
    (div_nonneg huu (by norm_num))
  have habs := PrepParams.absorb (u:ℝ) alpha huu husmall halpha
  change (∑ i ∈ O,(w i:ℝ)) + _ ≤ _
  calc
    _ ≤ (∑ i ∈ O,(w i:ℝ)) + (∑ j, dist (p.cli j) (p.loc (f j))) := add_le_add le_rfl hserved
    _ ≤ _ := hrun
    _ ≤ ((1+(u:ℝ))/(1-(u:ℝ))) * W + (alpha+(u:ℝ)/8) * (C/(1-u):ℚ) := by
      push_cast
      exact add_le_add hopen (mul_le_mul_of_nonneg_left hconnall ha)
    _ = ((1+(u:ℝ))/(1-(u:ℝ))) * W + ((alpha+(u:ℝ)/8)/(1-(u:ℝ)))*(C:ℝ) := by
      push_cast; ring
    _ ≤ (1+10*(u:ℝ))*W + (alpha+10*(u:ℝ))*C :=
      add_le_add (mul_le_mul_of_nonneg_right habs.1 hW) (mul_le_mul_of_nonneg_right habs.2 hC)
    _ = _ := by rw [heta]

/-- Weak comparison for any nonnegative rational opening weights and any feasible LP rows. -/
theorem weak (p : Input m n X) (hm : 0 < m) (hn : 0 < n)
    (oracle : GridOracle p.loc p.cli) (w : Fin m → ℚ) (hw : ∀ i, 0 ≤ w i) :
    ∃ seed : SetGreedy.State m,
      SetGreedy.openedCost (fun i ↦ (w i:ℝ)) seed +
        (∑ j, SetGreedy.near (fun j i ↦ (p.d j i:ℝ)) seed j) ≤
      (1+(1/1000)/((m+1:ℕ):ℝ)) * ((∑ i, w i * p.y i : ℚ):ℝ) +
      ((1+2/Real.exp 1)+(1/1000)/((m+1:ℕ):ℝ)) * (connLP p:ℝ) := by
  classical
  letI : NeZero n := ⟨hn.ne'⟩
  let U := PrepParams.inverse m
  let D := Complexity.grid m U
  let den := Complexity.stepDen m U
  let T := Complexity.rounds m U
  let u : ℚ := 1/U
  let tau : ℚ := u/m
  let g : ℝ := 1/D
  let s : ℝ := 1/den
  let alpha : ℝ := 1+2/Real.exp 1
  have vals := PrepParams.parameters m hm
  rcases vals with ⟨hD,hu0,hu,htau,hbudget,hgrid,hd,hmden⟩
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hden : (0:ℝ) < den := by exact_mod_cast hd
  have hden1 : (1:ℝ) ≤ den := by exact_mod_cast hd
  have hg : 0 < g := one_div_pos.mpr hD'
  have hunit : g*(D:ℝ)=1 := by dsimp [g]; field_simp
  have hstep : 0 ≤ s := (one_div_pos.mpr hden).le
  have hs1 : s ≤ 1 := (div_le_one hden).2 hden1
  have hbud : (m:ℝ)*s ≤ 1 := by
    change (m:ℝ)*(1/(den:ℝ)) ≤ 1
    rw [mul_one_div]
    exact (div_le_one hden).2 (by exact_mod_cast hmden)
  obtain ⟨P⟩ := Prepare.exists_data D u tau p.y p.x p.d hD hu0 hu htau
    (by simpa only [Fintype.card_fin] using hbudget) hgrid p.y0 p.y1 p.x0 p.xy p.d0 p.row
  let V := fun j ↦ ∑ i ∈ P.S j, g*dist (p.cli j) (p.loc i.1)
  have hA : 1 ≤ g*P.A.card := by
    calc
      _ = g*(D:ℝ) := hunit.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast P.count) hg.le
  have hmS (j) : g*(P.S j).card=1 := by rw [P.sizes,hunit]
  have hnear (j i) (hi : i ∈ P.S j) : dist (p.cli j) (p.loc i.1) ≤ (P.R j:ℝ) := by
    rw [p.metric]
    exact_mod_cast P.near j i hi
  have hrad (j) : (P.R j:ℝ) ≤ (D:ℝ)*V j := by
    have hsum : (P.R j:ℝ) ≤ ∑ i ∈ P.S j, (p.d j i.1:ℝ) := by exact_mod_cast P.radius_sum j
    apply hsum.trans_eq
    dsimp only [V]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [p.metric, ← mul_assoc, mul_comm (D:ℝ) g, hunit, one_mul]
  obtain ⟨O,f,hmO,hrun⟩ := oracle D P.A P.S (fun i ↦ (w i:ℝ)) (fun j ↦ (P.R j:ℝ))
    g s T hg hunit hstep hs1 hbud hA P.subset hmS hnear
    (fun j ↦ by exact_mod_cast P.radius_nonneg j) (fun i ↦ by exact_mod_cast hw i) hrad
  have hnO : O.Nonempty := ⟨f 0,hmO 0⟩
  let seed : SetGreedy.State m := ⟨O,hnO⟩
  have hV : 0 ≤ ∑ j,V j := sum_nonneg (fun j _ ↦
    sum_nonneg (fun a _ ↦ mul_nonneg hg.le (dist_nonneg (x:=p.cli j) (y:=p.loc a.1))))
  have hU : 1 ≤ U := by dsimp [U,PrepParams.inverse]; omega
  have err := ScheduleReal.error_budget m U hm hU
  have hcoef : (1+2/Real.exp 1)+5*(D:ℝ)*(1-s)^T +
      T*(s*g+(6+4*(m:ℝ))*s^2) ≤ alpha + (u:ℝ)/8 := by
    change _ ≤ (1+2/Real.exp 1)+((1/(U:ℚ):ℚ):ℝ)/8
    push_cast
    change 5*(D:ℝ)*(1-s)^T+T*(s*g+(6+4*(m:ℝ))*s^2) ≤ 1/(8*(U:ℝ)) at err
    linarith only [err, show (1/(U:ℝ))/8 = 1/(8*(U:ℝ)) by ring]
  have huu : (0:ℝ) ≤ (u:ℝ) := by exact_mod_cast hu0
  have husmall : (u:ℝ) ≤ 1/10 := by
    change ((1/(U:ℚ):ℚ):ℝ) ≤ 1/10
    push_cast
    have hU10 : (10:ℝ) ≤ U := by
      exact_mod_cast (show 10 ≤ U by dsimp [U,PrepParams.inverse]; omega)
    exact one_div_le_one_div_of_le (by norm_num) hU10
  have heta : 10*(u:ℝ) = (1/1000)/((m+1:ℕ):ℝ) := by
    dsimp [u,U,PrepParams.inverse]
    push_cast
    field_simp <;> norm_num
  refine ⟨seed, weak_of_seed_cost p w hw D u P huu husmall heta O hnO f hmO ?_⟩
  exact hrun.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef hV))

/-- Conditional only on the exact grid interface above. LPBridge supplies that interface from
    the proved physical single-pivot trajectory. The comparator need not minimize the LP. -/
theorem endpoint (p : Input m n X) (hm : 0 < m) (hn : 0 < n)
    (oracle : GridOracle p.loc p.cli) (z : ℝ) (hroot : 1+z=1+2*Real.exp (-(1+z))) :
    ∃ out : SetGreedy.State m,
      SetGreedy.openedCost (fun i ↦ (p.fee i:ℝ)) out +
        (∑ j, SetGreedy.near (fun j i ↦ (p.d j i:ℝ)) out j) ≤
      (1+z-(1/200)/((m+1:ℕ):ℝ)) * ((openLP p:ℝ)+(connLP p:ℝ)) := by
  let K := m+1
  have hK : (0:ℝ) < K := by dsimp [K]; positivity
  obtain ⟨d,hdp,hlo,hhi⟩ := Scalar.rational_scale (K:ℝ) z hK
  have hp : 0 ≤ z := by nlinarith [Real.exp_pos (-(1+z))]
  have hlog : 0 ≤ Real.log (d:ℝ) := by
    have hv : 0 ≤ (3/100 : ℝ)/K := by positivity
    linarith
  have hd : (1:ℝ) ≤ d := by simpa [Real.exp_log hdp] using Real.exp_le_exp.mpr hlog
  have hdq : 0 ≤ d := by exact_mod_cast hdp.le
  obtain ⟨seed,hseed⟩ := weak p hm hn oracle (fun i ↦ d*p.fee i)
    (fun i ↦ mul_nonneg hdq (p.fee0 i))
  have hopen : SetGreedy.openedCost (fun i ↦ ((d*p.fee i:ℚ):ℝ)) seed =
      (d:ℝ)*SetGreedy.openedCost (fun i ↦ (p.fee i:ℝ)) seed := by
    simp [SetGreedy.openedCost,mul_sum]
  have hfac : ((∑ i, (d*p.fee i)*p.y i : ℚ):ℝ) = (d:ℝ)*(openLP p:ℝ) := by
    simp [openLP,mul_sum,mul_assoc]
  rw [hopen,hfac] at hseed
  let f := fun i ↦ (p.fee i:ℝ)
  let D := fun j i ↦ (p.d j i:ℝ)
  let out := SetGreedy.orbit D f (SetGreedy.addFree f seed) (m+1)
  refine ⟨out,?_⟩
  apply SetGreedy.endpoint_from_seed D f seed (fun i ↦ by
    change 0 ≤ (p.fee i:ℝ)
    exact_mod_cast p.fee0 i)
    (d:ℝ) z hd (fun i ↦ (p.y i:ℝ)) (fun j i ↦ (p.x j i:ℝ))
    (openLP p:ℝ) (connLP p:ℝ) _ _ _ _ _ _ _ _ hseed hroot hlo.le hhi.le
  · simp [openLP,f]
  · simp [connLP,D]
  · change 0 ≤ ((∑ i, p.fee i*p.y i:ℚ):ℝ)
    exact_mod_cast sum_nonneg (fun i _ ↦ mul_nonneg (p.fee0 i) (p.y0 i))
  · change 0 ≤ ((∑ j, ∑ i, p.x j i*p.d j i:ℚ):ℝ)
    exact_mod_cast sum_nonneg (fun j _ ↦ sum_nonneg (fun i _ ↦ mul_nonneg (p.x0 j i) (p.d0 j i)))
  · exact fun j i ↦ by exact_mod_cast p.x0 j i
  · exact fun j i ↦ by exact_mod_cast p.xy j i
  · exact fun i ↦ by exact_mod_cast p.y0 i
  · exact fun j ↦ by exact_mod_cast p.row j

end
end UFL.LPInterface
