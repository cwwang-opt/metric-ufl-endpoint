import UFL.OuterWord
import UFL.BoundaryRanks

namespace UFL.OuterChoice
open Finset UFL.OuterWord UFL.BoundaryMeter UFL.BoundaryRanks

def ltKey {N b A k} {q : Fin N → ℚ} (f : ∀ i,Form b A (q i) k) (i j : Fin N)
    (address : ℕ) : Work Bool :=
  if i.val<j.val then
    let t := test (f i) (f j)
    ⟨t.value,t.ticks+address⟩
  else
    let t := test (f j) (f i)
    ⟨!t.value,t.ticks+address⟩

theorem ltKey_spec {N b A k} {q : Fin N → ℚ} (f : ∀ i,Form b A (q i) k)
    (i j : Fin N) (address : ℕ) :
    (ltKey f i j address).value=decide (ExecSelect.key q Fin.val i < ExecSelect.key q Fin.val j) ∧
    (ltKey f i j address).ticks ≤ budget b A (k+k+1)+2+address := by
  by_cases h : i.val<j.val
  · refine ⟨?_,by simpa [ltKey,h] using Nat.add_le_add_right (test_spec (f i) (f j)).2 address⟩
    simp only [ltKey,h,ite_true,(test_spec _ _).1,ExecSelect.key,Prod.Lex.toLex_lt_toLex]
    by_cases e : q i ≤ q j
    · simp [e] <;> exact e.lt_or_eq
    · simp [e] <;> exact ⟨(lt_of_not_ge e).le,(lt_of_not_ge e).ne'⟩
  · refine ⟨?_,by simpa [ltKey,h] using Nat.add_le_add_right (test_spec (f j) (f i)).2 address⟩
    simp only [ltKey,h,ite_false,(test_spec _ _).1,ExecSelect.key,Prod.Lex.toLex_lt_toLex]
    by_cases e : q j ≤ q i
    · simp [e,h,not_lt.mpr e]
    · simp [e,h,lt_of_not_ge e]

def leastBy {I : Type*} (cmp : I → I → Work Bool) (a : I) : List I → Work I
  | [] => ⟨a,0⟩
  | x::xs => let c := cmp x a
             let t := leastBy cmp (if c.value then x else a) xs
             ⟨t.value,c.ticks+t.ticks⟩

theorem leastBy_eq {I K : Type*} [LinearOrder K] (rank : I → K) (cmp : I → I → Work Bool)
    (hc : ∀ i j,(cmp i j).value=decide (rank i < rank j)) (xs : List I) (a : I) :
    (leastBy cmp a xs).value=(BoundaryRanks.least rank a xs).value := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => by_cases h : rank x < rank a <;> simp [leastBy,BoundaryRanks.least,call,hc,ih,h]

theorem leastBy_ticks {I : Type*} (cmp : I → I → Work Bool) (K : ℕ)
    (hc : ∀ i j,(cmp i j).ticks ≤ K) (xs : List I) (a : I) :
    (leastBy cmp a xs).ticks ≤ xs.length*K := by
  induction xs generalizing a with
  | nil => simp [leastBy]
  | cons x xs ih =>
    have h := Nat.add_le_add (hc x a) (ih (if (cmp x a).value then x else a))
    simpa only [leastBy,List.length_cons,Nat.succ_mul,Nat.add_comm] using h

def choose {N b A k} {q : Fin N → ℚ} (f : ∀ i,Form b A (q i) k) (S : Finset (Fin N))
    (hS : S.Nonempty) (layout : ℕ) : Work (Fin N) :=
  let xs := items Fin.val Fin.val_injective S
  let a := xs.head (items_ne Fin.val Fin.val_injective S hS)
  let t := leastBy (fun i j ↦ ltKey f i j layout) a xs
  ⟨t.value,layout+t.ticks⟩

def chooseBudget (N b A k layout : ℕ) := layout+N*(budget b A (k+k+1)+2+layout)

theorem choose_spec {N b A k} {q : Fin N → ℚ} (f : ∀ i,Form b A (q i) k) (S : Finset (Fin N))
    (hS : S.Nonempty) (layout : ℕ) :
    (choose f S hS layout).value=ExecSelect.argmin q Fin.val Fin.val_injective S hS ∧
    (choose f S hS layout).ticks ≤ chooseBudget N b A k layout := by
  let xs := items Fin.val Fin.val_injective S
  let a := xs.head (items_ne Fin.val Fin.val_injective S hS)
  let cmp := fun i j ↦ ltKey f i j layout
  have e := leastBy_eq (ExecSelect.key q Fin.val) cmp (fun i j ↦ (ltKey_spec f i j layout).1) xs a
  have hn : xs.length ≤ N := by simpa [xs,items_length] using S.card_le_univ
  have h := leastBy_ticks cmp _ (fun i j ↦ (ltKey_spec f i j layout).2) xs a
  exact ⟨e.trans (BoundaryRanks.choose_eq q Fin.val Fin.val_injective S hS),
    Nat.add_le_add_left (h.trans (Nat.mul_le_mul_right _ hn)) layout⟩

end UFL.OuterChoice
