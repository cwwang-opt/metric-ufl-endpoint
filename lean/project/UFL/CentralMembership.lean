import UFL.PhaseSupplier
import UFL.BoundarySortWork

/-! Element comparisons of the physical adaptive score-preparation membership
    tests, including both preparations per scored branch and the update. -/
namespace UFL.CentralMembership
open UFL.Controller UFL.RunHeights UFL.BinaryChooser UFL.SlotKernels

def guard (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) (j : Fin J)
    (xs : List (Fin N)) (i : Fin N) : Bool × ℕ :=
  let a := probe i xs
  if !a.1 then (false,a.2)
  else match z with
    | none => (true,a.2)
    | some h =>
      let b := probe h xs
      (if b.1 then (RationalSetupCost.threshold p u hp j i h).1 else true,a.2+b.2)

theorem guard_spec (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) (j : Fin J)
    (xs : List (Fin N)) (hx : ∀ i, i ∈ xs ↔ i ∈ p.track j) (i : Fin N) :
    (guard p u hp z j xs i).1=(RationalSetupCost.keep p u hp z j i).1 ∧
    (guard p u hp z j xs i).2 ≤ 2*xs.length := by
  have a := probe_spec i xs
  have first : (probe i xs).1=decide (i∈p.track j) := by rw [a.1]; simp only [hx]
  by_cases hi : i∈p.track j
  · cases z with
    | none => simp [guard,RationalSetupCost.keep,first,hi]; omega
    | some h =>
      have b := probe_spec h xs
      have second : (probe h xs).1=decide (h∈p.track j) := by rw [b.1]; simp only [hx]
      by_cases hh : h∈p.track j <;> simp [guard,RationalSetupCost.keep,first,second,hi,hh] <;> omega
  · simp [guard,RationalSetupCost.keep,first,hi]; omega

def row (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) (j : Fin J) : ℕ :=
  let xs := PhaseSupplier.ordered (p.track j)
  xs.length^2+∑ i : Fin N, (guard p u hp z j xs i).2

theorem covers_order (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) (j : Fin J)
    (rep : List (Fin N)) (hr : (rep:Multiset (Fin N))=(p.track j).val) :
    let sorted := BoundarySortWork.sortMeter (fun a b : Fin N ↦ decide (a≤b)) rep
    sorted.2+(∑ i : Fin N, (guard p u hp z j sorted.1 i).2) ≤ row p u hp z j := by
  obtain ⟨he,hb⟩ := BoundarySortWork.finite_spec (p.track j) rep hr
  change _+_ ≤ ((PhaseSupplier.ordered (p.track j)).length)^2+_
  rw [he,PhaseSupplier.ordered_length]
  exact Nat.add_le_add_right hb _

def pass (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) :=
  ∑ j : Fin J, row p u hp z j

theorem one_pass (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) :
    pass p u hp z ≤ J*(N^2+N*(2*N)) := by
  have each (j : Fin J) : row p u hp z j ≤ N^2+N*(2*N) := by
    let xs := PhaseSupplier.ordered (p.track j)
    have hlen : xs.length ≤ N := by simpa [xs] using (Finset.card_le_univ (p.track j))
    have hs : (∑ i : Fin N, (guard p u hp z j xs i).2) ≤ ∑ _i : Fin N, (2*N) := by
      apply Finset.sum_le_sum
      intro i _
      exact (guard_spec p u hp z j xs (fun _ ↦ PhaseSupplier.mem_ordered _ _) i).2.trans (by omega)
    have hb : (∑ i : Fin N, (guard p u hp z j xs i).2) ≤ N*(2*N) := by simpa using hs
    exact Nat.add_le_add (Nat.pow_le_pow_left hlen 2) hb
  calc
    pass p u hp z ≤ ∑ _j : Fin J, (N^2+N*(2*N)) := Finset.sum_le_sum fun j _ ↦ each j
    _ = _ := by simp

def duels (next : Option (Fin N) → Fin N → Option (Fin N)) :
    List (Fin N) → Option (Fin N) → List (Option (Fin N)) × Option (Fin N)
  | [],a => ([],a)
  | i::is,a => let tail := duels next is (next a i); (a::some i::tail.1,tail.2)

theorem duel_count (next : Option (Fin N) → Fin N → Option (Fin N)) (xs : List (Fin N)) (a : Option (Fin N)) :
    (duels next xs a).1.length=2*xs.length ∧ (duels next xs a).2=xs.foldl next a := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih => obtain ⟨he,hf⟩ := ih (next a i); exact ⟨by simp [duels,he,Nat.mul_add],hf⟩

def actions (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hn : N ≤ M) :=
  let next := fun a i ↦ (duel p u M hp hn a (some i)).value
  let first := duels next (List.finRange N) none
  (first.1++List.replicate (2*N) first.2,first.2)

theorem actions_spec (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hn : N ≤ M) :
    (actions p u M hp hn).1.length=4*N ∧ (actions p u M hp hn).2=p.pivot := by
  let next := fun a i ↦ (duel p u M hp hn a (some i)).value
  have rule : next=(fun a i ↦ p.improve a (some i)) :=
    funext (fun a ↦ funext (fun i ↦ (duel p u M hp hn a (some i)).correct))
  obtain ⟨he,hf⟩ := duel_count next (List.finRange N) none
  constructor
  · change (_++List.replicate _ _).length=_
    rw [List.length_append,List.length_replicate,he,List.length_finRange]; omega
  · change (duels next _ _).2=_; rw [hf,rule]; rfl

def work (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hn : N ≤ M) : ℕ :=
  let a := actions p u M hp hn
  2*(a.1.map (pass p u hp)).sum + (match a.2 with | none => 0 | some h => pass p u hp (some h))

def bound (N J : ℕ) := (2*(4*N)+1)*(J*(N^2+N*(2*N)))

theorem total (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hn : N ≤ M) :
    work p u M hp hn ≤ bound N J := by
  let a := actions p u M hp hn
  let B := J*(N^2+N*(2*N))
  have sum (ks : List (Option (Fin N))) : (ks.map (pass p u hp)).sum ≤ ks.length*B := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      have hb : pass p u hp k ≤ B := one_pass p u hp k
      simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm] using Nat.add_le_add hb ih
  have h := sum a.1
  have len : a.1.length=4*N := (actions_spec p u M hp hn).1
  rw [len] at h
  have last : (match a.2 with | none => 0 | some h => pass p u hp (some h)) ≤ B := by
    cases a.2 with | none => exact Nat.zero_le _ | some j => exact one_pass p u hp (some j)
  exact (Nat.add_le_add (Nat.mul_le_mul_left 2 h) last).trans_eq (by unfold B bound; ring)

end UFL.CentralMembership
