import UFL.BoundaryRanks

/-! A traced version that recomputes the minimum inside each `choose` predicate, as the
    generic generated C does. All rank evaluations in that repeated pass are charged. -/

namespace UFL.BoundaryRepeated
open Finset UFL.BoundaryMeter UFL.BoundaryRanks
variable {I : Type*}

def seek (p : I → Work Bool) (fallback : I) : List I → Work I
  | [] => ⟨fallback,0⟩
  | x::xs => let z := p x
             if z.value then ⟨x,z.ticks⟩
             else let t := seek p fallback xs; ⟨t.value,z.ticks+t.ticks⟩

theorem seek_unique (p : I → Work Bool) (fallback : I) (xs : List I) (winner : I)
    (hm : winner∈xs) (hp : ∀ i∈xs, (p i).value=true ↔ i=winner) :
    (seek p fallback xs).value=winner := by
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    by_cases hw : x=winner
    · have h := (hp x (by simp)).mpr hw
      simpa only [seek,h,ite_true] using hw
    · have h := mt (hp x (by simp)).mp hw
      have hx : (p x).value=false := by cases h' : (p x).value <;> simp_all
      have htail : winner∈xs := (List.mem_cons.mp hm).resolve_left (Ne.symm hw)
      simpa only [seek,hx,Bool.false_eq_true,ite_false] using ih htail
        (fun i hi ↦ hp i (List.mem_cons_of_mem x hi))

theorem seek_ticks (p : I → Work Bool) (fallback : I) (xs : List I) (b : ℕ) (hp : ∀ i,(p i).ticks ≤ b) :
    (seek p fallback xs).ticks ≤ xs.length*b := by
  induction xs with
  | nil => simp [seek]
  | cons x xs ih =>
    have hx := hp x
    cases h : (p x).value <;> simp only [seek,h,Bool.false_eq_true,↓reduceIte,List.length_cons,Nat.succ_mul]
    all_goals omega

def probe {K : Type*} [LinearOrder K] (rank : I → K) (a : I) (xs : List I) (x : I) :=
  let xrank := call rank x
  let m := least rank a xs
  let low := call rank m.value
  (⟨decide (xrank.value=low.value),xrank.ticks+m.ticks+low.ticks⟩ : Work Bool)

def rankSearch (cost : I → ℚ) (index : I → ℕ) (hi : Function.Injective index) (A : Finset I)
    (h : A.Nonempty) : Work I :=
  let xs := items index hi A
  let a := xs.head (items_ne index hi A h)
  seek (probe (ExecSelect.key cost index) a xs) a xs

theorem search_eq [DecidableEq I] (cost : I → ℚ) (index : I → ℕ) (hi : Function.Injective index)
    (A : Finset I) (h : A.Nonempty) : (rankSearch cost index hi A h).value=ExecSelect.argmin cost index hi A h := by
  let xs := items index hi A
  let a := xs.head (items_ne index hi A h)
  let rank := ExecSelect.key cost index
  let winner := (least rank a xs).value
  have hw : winner∈xs := by
    rcases (least_spec rank xs a).1 with he | hm
    · rw [show winner=a from he]; exact List.head_mem _
    · exact hm
  have eq := seek_unique (probe rank a xs) a xs winner hw (fun i _ ↦ by
    change decide (rank i=rank winner)=true ↔ i=winner
    constructor
    · intro h; exact ExecSelect.key_injective cost index hi (of_decide_eq_true h)
    · rintro rfl; exact decide_eq_true rfl)
  exact eq.trans (choose_eq cost index hi A h)

theorem search_ticks (cost : I → ℚ) (index : I → ℕ) (hi : Function.Injective index)
    (A : Finset I) (h : A.Nonempty) : (rankSearch cost index hi A h).ticks ≤ A.card*(2*A.card+2) := by
  let xs := items index hi A
  let a := xs.head (items_ne index hi A h)
  let rank := ExecSelect.key cost index
  have hh (i) : (probe rank a xs i).ticks ≤ 2*A.card+2 := by
    simp only [probe,call,least_ticks,xs,items_length]
    omega
  simpa only [rankSearch,xs,a,rank,items_length] using seek_ticks (probe rank a xs) a xs _ hh

theorem prefix_rank_bound [DecidableEq I] (cost : I → ℚ) (index : I → ℕ) (hi : Function.Injective index)
    (k : ℕ) (A : Finset I) : let run := prefixRun (rankSearch cost index hi) k A
    run.value=ExecSelect.firstK cost index hi k A ∧ run.ticks ≤ k*(A.card*(2*A.card+2)) := by
  refine ⟨prefix_value cost index hi _ (search_eq cost index hi) k A,prefix_budget _ k _ A ?_⟩
  intro S hs h
  have hc := card_le_card hs
  exact (search_ticks cost index hi S h).trans (Nat.mul_le_mul hc (by omega))

#print axioms UFL.BoundaryRepeated.prefix_rank_bound

end UFL.BoundaryRepeated
