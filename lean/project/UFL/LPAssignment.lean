import UFL.LPInterface

/-! The conventional integral opening/assignment formulation, including empty sides. -/

open Finset
open scoped BigOperators

namespace UFL.LPInterface

theorem assignment_endpoint {m n : ℕ} {X : Type*} [PseudoMetricSpace X]
    (p : Input m n X) (oracle : GridOracle p.loc p.cli)
    (rho : ℝ) (hroot : rho = 1+2*Real.exp (-rho)) :
    ∃ O : Finset (Fin m), ∃ a : Fin n → Fin m, (∀ j, a j ∈ O) ∧
      (∑ i ∈ O,(p.fee i:ℝ)) + (∑ j,(p.d j (a j):ℝ)) ≤
      (rho-(1/200)/((m+1:ℕ):ℝ)) * ((openLP p:ℝ)+(connLP p:ℝ)) := by
  classical
  by_cases hn : n=0
  · subst n
    refine ⟨∅, Fin.elim0, (fun j ↦ Fin.elim0 j), ?_⟩
    have hr : 1 ≤ rho := by linarith only [Real.exp_pos (-rho), hroot]
    have hK : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
    have hsmall := div_le_self (show (0:ℝ) ≤ 1/200 by norm_num) hK
    have hcoeff : 0 ≤ rho-(1/200)/((m+1:ℕ):ℝ) := by linarith
    have hfee : 0 ≤ (openLP p:ℝ) := by
      change (0:ℝ) ≤ ((∑ i, p.fee i * p.y i : ℚ):ℝ)
      exact_mod_cast (sum_nonneg (s:=univ) (fun i _ ↦ mul_nonneg (p.fee0 i) (p.y0 i)))
    simpa [connLP] using mul_nonneg hcoeff hfee
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hm : 0 < m := by
    by_contra he
    have hz : m=0 := by omega
    subst m
    have bad := p.row ⟨0,hn'⟩
    simp at bad
  have hsum : 1+(rho-1)=rho := by ring
  obtain ⟨out,hout⟩ := endpoint p hm hn' oracle (rho-1) (by rwa [hsum])
  rw [hsum] at hout
  have ex (j : Fin n) : ∃ i ∈ out.sites,
      (p.d j i:ℝ) = SetGreedy.near (fun j i ↦ (p.d j i:ℝ)) out j := by
    obtain ⟨i,hi,hmin⟩ := out.sites.exists_min_image (fun i ↦ (p.d j i:ℝ)) out.nonempty
    exact ⟨i,hi,le_antisymm (Finset.le_inf' out.nonempty _ hmin)
      (Finset.inf'_le (fun k ↦ (p.d j k:ℝ)) hi)⟩
  choose a ha he using ex
  refine ⟨out.sites,a,ha,?_⟩
  simpa only [he,SetGreedy.openedCost] using hout

end UFL.LPInterface
