import UFL.RegretProgram

namespace UFL.Regret
open Finset
variable {m n : ℕ}

/-- One tested candidate and, if admitted, one comparison of lexicographic keys. -/
def scan {I K : Type*} [LinearOrder K] (admit : I → Bool) (rank : I → K) :
    List I → I → I × ℕ
  | [], best => (best,0)
  | i::is, best =>
    let ok := admit i
    let next := if ok && decide (rank i < rank best) then i else best
    let suffix := scan admit rank is next
    (suffix.1, suffix.2 + (if ok then 2 else 1))

theorem scan_spec {I K : Type*} [LinearOrder K] (admit : I → Bool) (rank : I → K)
    (xs : List I) (best : I) (hb : admit best = true) :
    let r := scan admit rank xs best
    admit r.1 = true ∧ rank r.1 ≤ rank best ∧
    (∀ i ∈ xs, admit i = true → rank r.1 ≤ rank i) ∧ r.2 ≤ 2*xs.length := by
  induction xs generalizing best with
  | nil => simp [scan,hb]
  | cons i xs ih =>
    by_cases hi : admit i = true
    · by_cases hr : rank i < rank best
      · obtain ⟨ha,hle,hm,hcnt⟩ := ih i hi
        simp only [scan,hi,hr,decide_true,Bool.and_self,ite_true,List.length_cons]
        refine ⟨ha,hle.trans hr.le,fun j hj hjadm => ?_,by omega⟩
        rcases List.mem_cons.mp hj with rfl|hj
        · exact hle
        · exact hm j hj hjadm
      · obtain ⟨ha,hle,hm,hcnt⟩ := ih best hb
        simp only [scan,hi,hr,decide_false,Bool.and_false,ite_false,ite_true,List.length_cons,
          Bool.false_eq_true]
        refine ⟨ha,hle,fun j hj hjadm => ?_,by omega⟩
        rcases List.mem_cons.mp hj with rfl|hj
        · exact hle.trans (le_of_not_gt hr)
        · exact hm j hj hjadm
    · have hi' : admit i = false := by cases h : admit i <;> simp_all
      obtain ⟨ha,hle,hm,hcnt⟩ := ih best hb
      simp only [scan,hi',Bool.false_and,ite_false,List.length_cons,Bool.false_eq_true]
      refine ⟨ha,hle,fun j hj hjadm => ?_,by omega⟩
      rcases List.mem_cons.mp hj with rfl|hj
      · exact False.elim (hi hjadm)
      · exact hm j hj hjadm

def minScan (score : Fin m → ℚ) (A : Fin m → Bool) (base : Fin m) : Fin m × ℕ :=
  scan A (UFL.ExecSelect.key score Fin.val) (List.finRange m) base

theorem minScan_spec (score : Fin m → ℚ) (A : Fin m → Bool) (base : Fin m) (hb : A base=true)
    (S : Finset (Fin m)) (hS : ∀ i, i ∈ S ↔ A i=true) :
    let m₀ := UFL.ExecSelect.argmin score Fin.val Fin.val_injective S ⟨base,(hS _).2 hb⟩
    (minScan score A base).1 = m₀ ∧ (minScan score A base).2 ≤ 2*m := by
  let k := UFL.ExecSelect.key score Fin.val
  let r := minScan score A base
  let hne : S.Nonempty := ⟨base,(hS _).2 hb⟩
  let w := UFL.ExecSelect.argmin score Fin.val Fin.val_injective S hne
  obtain ⟨hr,_,hmin,hcnt⟩ := scan_spec A k (List.finRange m) base hb
  change A r.1 = true at hr
  obtain ⟨hw,hwmin⟩ := UFL.ExecSelect.select_spec S hne k
    (UFL.ExecSelect.key_injective score Fin.val Fin.val_injective)
  change w ∈ S at hw
  change ∀ i ∈ S, k w ≤ k i at hwmin
  refine ⟨UFL.ExecSelect.key_injective score Fin.val Fin.val_injective (le_antisymm ?_ ?_),?_⟩
  · exact hmin w (by simp) ((hS _).1 hw)
  · exact hwmin r.1 ((hS _).2 hr)
  · simpa [minScan,r,k] using hcnt

def rowScan (D : Data m n) (μ : ℕ) (s : Counts m n) (j : Fin n) :=
  minScan (price D μ s j) (fun i => decide (D.fee i+D.dist j i ≤ D.B)) (D.base j)

theorem rowScan_spec (D : Data m n) (μ : ℕ) (s : Counts m n) (j : Fin n) :
    (rowScan D μ s j).1 = (move D μ s).dest j ∧ (rowScan D μ s j).2 ≤ 2*m := by
  simpa [rowScan,move] using minScan_spec (price D μ s j)
    (fun i => decide (D.fee i+D.dist j i ≤ D.B)) (D.base j) (by simp [D.base_ok])
    (arcs D j) (by intro i; simp [arcs])

def firstScan (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (i₀ : Fin m) (j : Fin n) :=
  minScan (fun i => f i+d j i) (fun _ => true) i₀

end UFL.Regret
