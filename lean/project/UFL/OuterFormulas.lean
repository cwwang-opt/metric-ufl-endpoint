import UFL.OuterWord
import UFL.BoundaryRanks
import UFL.BoundaryDistances
import UFL.BoundaryObjective

namespace UFL.OuterFormulas
open Finset UFL.OuterWord UFL.ScoreBits UFL.RatHeight UFL.BoundaryRanks UFL.RationalProblem
open scoped BigOperators

def lower {I : Type*} (q : I → ℚ) (a : I) : List I → ℚ
  | [] => q a
  | i::is => min (q i) (lower q a is)

theorem le_lower {I : Type*} (q : I → ℚ) (a : I) (xs : List I) (r : ℚ) :
    r ≤ lower q a xs ↔ r ≤ q a ∧ ∀ i∈xs,r ≤ q i := by
  induction xs with
  | nil => simp [lower]
  | cons i is ih => rw [lower,le_min_iff,ih]; simp only [List.forall_mem_cons]; tauto

def lowerForm {I : Type*} {b A} {q : I → ℚ} (f : ∀ i,Form b A (q i) 1) (a : I) :
    (xs : List I) → Form b A (lower q a xs) (1+xs.length*2)
  | [] => f a
  | i::is => grow (node .low (f i) (lowerForm f a is)) (by simp only [List.length_cons,Nat.succ_mul]; omega)

variable {m n b A : ℕ}

def nearLen (m : ℕ) := 1+m*2

def near {d : Fin n → Fin m → ℚ} (f : ∀ j i, Form b A (d j i) 1) (s : SetGreedy.State m)
    (j : Fin n) : Form b A (GreedyRat.near d s j) (nearLen m) :=
  let xs := items Fin.val Fin.val_injective s.sites
  let a := xs.head (items_ne Fin.val Fin.val_injective s.sites s.nonempty)
  have ha : a∈s.sites := (items_mem _ _ _ _).mp (List.head_mem _)
  have hv := (le_lower (d j) a xs (lower (d j) a xs)).mp (le_refl _)
  have ee : lower (d j) a xs=GreedyRat.near d s j :=
    le_antisymm (le_inf' s.nonempty _ (fun i hi ↦ hv.2 i ((items_mem _ _ _ _).mpr hi)))
      ((le_lower _ _ _ _).mpr ⟨inf'_le _ ha,fun i hi ↦ inf'_le (d j) ((items_mem _ _ _ _).mp hi)⟩)
  have hlen : xs.length ≤ m := by simpa [xs,items_length] using s.sites.card_le_univ
  have hf := grow (lowerForm (f j) a xs) (Nat.add_le_add_left (Nat.mul_le_mul_right 2 hlen) 1)
  ee ▸ hf

def scoreLen (m n : ℕ) := 1+n*(nearLen m+4+1)+1+1

def score (p : Instance m n) (dist : ∀ j i,Form b A (p.d j i) 1)
    (fee : ∀ i,Form b A (p.fee i) 1) (s : SetGreedy.State m) (i : Fin m) :
    Form b A (GreedyRat.score p.d p.fee s i) (scoreLen m n) :=
  let q := fun j ↦ max (GreedyRat.near p.d s j-p.d j i) 0
  let term := fun j ↦ node .high (node .sub (near dist s j) (dist j i)) (constant 0 (zero_b b))
  let t := total (q:=q) term (List.finRange n)
  have hsum : ((List.finRange n).map q).sum=∑ j,q j := (Fin.sum_univ_def q).symm
  let v := node .div t (fee i)
  have e : ScalarProgram.gate .div (((List.finRange n).map q).sum) (p.fee i)=GreedyRat.score p.d p.fee s i := by
    change _ / _ = _
    rw [hsum]; rfl
  have bound : 1+(List.finRange n).length*(nearLen m+1+1+1+1+1)+1+1 ≤ scoreLen m n := by
    simp only [List.length_finRange,scoreLen]; rfl
  e ▸ grow v bound

def stateLen (m n : ℕ) := (1+m*(1+1))+(1+n*(nearLen m+1))+1

def objective (p : Instance m n) (dist : ∀ j i,Form b A (p.d j i) 1)
    (fee : ∀ i,Form b A (p.fee i) 1) (s : SetGreedy.State m) :
    Form b A (ExecPipeline.stateCost p s) (stateLen m n) :=
  let xs := s.sites.sort (· ≤ ·)
  let f := total fee xs
  let c := total (near dist s) (List.finRange n)
  have e1 : (xs.map p.fee).sum=∑ i∈s.sites,p.fee i := by
    have h := List.sum_toFinset p.fee (Finset.sort_nodup s.sites (· ≤ ·))
    simpa [xs] using h.symm
  have e2 := (Fin.sum_univ_def (GreedyRat.near p.d s)).symm
  have eq : (xs.map p.fee).sum+((List.finRange n).map (GreedyRat.near p.d s)).sum=ExecPipeline.stateCost p s := by
    rw [e1,e2]; rfl
  have hlen : xs.length ≤ m := by simpa [xs] using s.sites.card_le_univ
  have h : (1+xs.length*(1+1))+(1+(List.finRange n).length*(nearLen m+1))+1 ≤ stateLen m n := by
    simp only [List.length_finRange,stateLen]; gcongr
  eq ▸ grow (node .add f c) h

end UFL.OuterFormulas
