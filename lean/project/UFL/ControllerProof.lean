import UFL.Controller

namespace UFL.Controller.Data
open UFL.DeRand Finset
variable {N J : ℕ} (p : Data N J)

/-- A positive-probability source always wins over a forbidden source.
Among allowed sources the score decreases. This treats zero idle weight. -/
def Ahead (a b : Option (Fin N)) : Prop :=
  0 < p.probability b → 0 < p.probability a ∧ p.score a ≤ p.score b

theorem ahead_self (a) : p.Ahead a a := fun h => ⟨h,le_rfl⟩

theorem ahead_trans {a b c} (h : p.Ahead a b) (h' : p.Ahead b c) : p.Ahead a c := by
  intro hc
  obtain ⟨hb,hbc⟩ := h' hc
  obtain ⟨ha,hab⟩ := h hb
  exact ⟨ha,hab.trans hbc⟩

theorem improve_spec (a b) : p.Ahead (p.improve a b) a ∧ p.Ahead (p.improve a b) b := by
  unfold improve Ahead
  split_ifs <;> grind

theorem fold_spec (a : Option (Fin N)) (ks : List (Fin N)) :
    let out := ks.foldl (fun z i => p.improve z (some i)) a
    p.Ahead out a ∧ ∀ i ∈ ks, p.Ahead out (some i) := by
  induction ks generalizing a with
  | nil => exact ⟨p.ahead_self _,by simp⟩
  | cons i is ih =>
    obtain ⟨h,hl⟩ := ih (p.improve a (some i))
    obtain ⟨ha,hi⟩ := p.improve_spec a (some i)
    refine ⟨p.ahead_trans h ha,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact p.ahead_trans h hi
    · exact hl k hk

theorem pivot_ahead (z : Option (Fin N)) : p.Ahead p.pivot z := by
  obtain ⟨h,hs⟩ := p.fold_spec none (List.finRange N)
  cases z with
  | none => exact h
  | some i => exact hs i (List.mem_finRange i)

theorem probability_sum : ∑ z, p.probability z = 1 := by
  rw [Fintype.sum_option]
  simp [probability,nsmul_eq_mul]

theorem pivot_positive : 0 < p.probability p.pivot := by
  by_contra! h
  have ho (z) : p.probability z ≤ 0 := by
    by_contra! hz
    exact (not_lt_of_ge h) ((p.pivot_ahead z hz).1)
  have := sum_nonpos (s:=univ) (fun z _ => ho z)
  rw [p.probability_sum] at this
  norm_num at this

theorem pivot_mean (h : ∀ z, 0 ≤ p.probability z) :
    p.score p.pivot ≤ ∑ z, p.probability z * p.score z := by
  calc
    _ = ∑ z, p.probability z * p.score p.pivot := by rw [← sum_mul,p.probability_sum,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro z _
      by_cases hz : 0 < p.probability z
      · exact mul_le_mul_of_nonneg_left ((p.pivot_ahead z hz).2) (h z)
      · simp [le_antisymm (le_of_not_gt hz) (h z)]

theorem choose_spec (hw : ∀ z, 0 ≤ p.probability z) (hv : ∀ z, Valid (p.remaining z)) :
    0 < p.probability p.choose.1 ∧ Vertex p.choose.2 ∧
    Compatible (p.remaining p.choose.1) p.choose.2 ∧
    (p.source p.choose.1).value p.choose.2 ≤ ∑ z, p.probability z * p.score z := by
  let z := p.pivot
  let u := p.source z
  let ts := u.expanded.terms
  have eq : p.choose.2 = fullRound ts (p.remaining z) :=
    greedyBy_eq _ _ (fast_input_value u) _ _
  refine ⟨p.pivot_positive,?_,?_,?_⟩
  · rw [eq]; exact full_vertex _ _
  · rw [eq]; exact greedy_compatible _ _ _
  change u.value _ ≤ _
  rw [fast_input_value,eq]
  have red := greedy_le ts (List.finRange N) (p.remaining z) (hv z)
  apply red.trans
  exact (fast_input_value u (p.remaining z)).symm.le.trans (p.pivot_mean hw)

end UFL.Controller.Data
