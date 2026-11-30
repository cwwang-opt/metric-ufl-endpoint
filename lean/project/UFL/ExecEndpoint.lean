import UFL.GreedyExec
import UFL.LPInterface

/-! An actual rational seed can be augmented by the executable finite-set algorithm. -/

open Finset
open scoped BigOperators

namespace UFL.ExecEndpoint
open UFL.LPInterface

variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X]

theorem from_weak (p : Input m n X) (d : ℚ) (z : ℝ) (seed : SetGreedy.State m)
    (hd : (1:ℝ) ≤ d) (hroot : 1+z = 1+2*Real.exp (-(1+z)))
    (hlo : z+(3/100)/((m+1:ℕ):ℝ) ≤ Real.log (d:ℝ))
    (hhi : Real.log (d:ℝ) ≤ z+(4/100)/((m+1:ℕ):ℝ))
    (hseed : SetGreedy.openedCost (fun i ↦ ((d*p.fee i:ℚ):ℝ)) seed +
        (∑ j, SetGreedy.near (fun j i ↦ (p.d j i:ℝ)) seed j) ≤
      (1+(1/1000)/((m+1:ℕ):ℝ)) * ((∑ i,(d*p.fee i)*p.y i:ℚ):ℝ) +
      ((1+2/Real.exp 1)+(1/1000)/((m+1:ℕ):ℝ))*(connLP p:ℝ)) :
    let out := GreedyExec.run p.d p.fee seed
    SetGreedy.openedCost (fun i ↦ (p.fee i:ℝ)) out +
      (∑ j, SetGreedy.near (fun j i ↦ (p.d j i:ℝ)) out j) ≤
      (1+z-(1/200)/((m+1:ℕ):ℝ))*((openLP p:ℝ)+(connLP p:ℝ)) := by
  have hopen : SetGreedy.openedCost (fun i ↦ ((d*p.fee i:ℚ):ℝ)) seed =
      (d:ℝ)*SetGreedy.openedCost (fun i ↦ (p.fee i:ℝ)) seed := by
    simp [SetGreedy.openedCost,mul_sum]
  have hfac : ((∑ i, (d*p.fee i)*p.y i : ℚ):ℝ) = (d:ℝ)*(openLP p:ℝ) := by
    simp [openLP,mul_sum,mul_assoc]
  rw [hopen,hfac] at hseed
  let f := fun i ↦ (p.fee i:ℝ)
  let D := fun j i ↦ (p.d j i:ℝ)
  rw [GreedyExec.run_eq]
  apply SetGreedy.endpoint_from_seed D f seed (fun i ↦ by
    change 0 ≤ (p.fee i:ℝ)
    exact_mod_cast p.fee0 i)
    (d:ℝ) z hd (fun i ↦ (p.y i:ℝ)) (fun j i ↦ (p.x j i:ℝ))
    (openLP p:ℝ) (connLP p:ℝ) _ _ _ _ _ _ _ _ hseed hroot hlo hhi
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

end UFL.ExecEndpoint
