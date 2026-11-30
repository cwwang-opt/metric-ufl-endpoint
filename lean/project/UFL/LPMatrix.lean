import Mathlib

/-! Ordinary rational matrix presentation of the natural UFL relaxation.
Every row is indexed explicitly. Homogeneous feasibility has only the zero
ray, which rules out the unbounded output of a general LP optimizer. -/
namespace UFL.LPMatrix
open Finset Matrix
variable {m n : ℕ}

abbrev Var (m n : ℕ) := Fin m ⊕ (Fin n × Fin m)
abbrev Row (m n : ℕ) := Var m n ⊕ (Fin m ⊕ ((Fin n × Fin m) ⊕ (Fin n × Bool)))

def unitVec {K : Type*} [DecidableEq K] (a : K) (i : K) : ℚ := if i=a then 1 else 0
def dot {K : Type*} [Fintype K] (a v : K → ℚ) : ℚ := ∑ i, a i*v i

theorem dot_unit {K : Type*} [DecidableEq K] [Fintype K] (a:K) (v: K → ℚ) :
    dot (unitVec a) v = v a := by simp [dot,unitVec,ite_mul]

theorem dot_neg {K : Type*} [Fintype K] (a v:K→ℚ) :
    dot (fun i => -a i) v = -dot a v := by simp [dot,neg_mul,sum_neg_distrib]

theorem dot_sub {K : Type*} [Fintype K] (a b v:K→ℚ) :
    dot (fun i => a i-b i) v = dot a v-dot b v := by simp [dot,sub_mul,sum_sub_distrib]

def demand (j : Fin n) (i : Var m n) : ℚ := ∑ k:Fin m, unitVec (.inr (j,k)) i

theorem dot_demand (j:Fin n) (v:Var m n→ℚ) :
    dot (demand j) v = ∑ k:Fin m, v (.inr (j,k)) := by
  unfold dot demand
  simp_rw [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun k _ => dot_unit _ v)

def coeff : Row m n → Var m n → ℚ
  | .inl k => fun i => -unitVec k i
  | .inr (.inl k) => unitVec (.inl k)
  | .inr (.inr (.inl k)) => fun i => unitVec (.inr k) i - unitVec (.inl k.2) i
  | .inr (.inr (.inr (j,false))) => demand j
  | .inr (.inr (.inr (j,true))) => fun i => -demand j i

def rhs : Row m n → ℚ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (_,false))) => 1
  | .inr (.inr (.inr (_,true))) => -1

def feasible (v : Var m n → ℚ) : Prop :=
  (∀ k, 0 ≤ v k) ∧ (∀ i, v (.inl i) ≤ 1) ∧
    (∀ j i, v (.inr (j,i)) ≤ v (.inl i)) ∧ (∀ j, ∑ i, v (.inr (j,i)) = 1)

theorem matrix_iff (v : Var m n → ℚ) :
    (∀ r, dot (coeff r) v ≤ rhs r) ↔ feasible v := by
  constructor
  · intro h
    refine ⟨fun k => ?_,fun i => ?_,fun j i => ?_,fun j => ?_⟩
    · simpa [coeff,rhs,dot_neg,dot_unit] using h (.inl k)
    · simpa [coeff,rhs,dot_unit] using h (.inr (.inl i))
    · simpa [coeff,rhs,dot_sub,dot_unit,sub_nonpos] using h (.inr (.inr (.inl (j,i))))
    · apply le_antisymm
      · simpa [coeff,rhs,dot_demand] using h (.inr (.inr (.inr (j,false))))
      · simpa [coeff,rhs,dot_neg,dot_demand] using h (.inr (.inr (.inr (j,true))))
  · rintro ⟨hn,hu,hl,hd⟩ (k|k|⟨j,i⟩|⟨j,b⟩)
    · simpa [coeff,rhs,dot_neg,dot_unit] using hn k
    · simpa [coeff,rhs,dot_unit] using hu k
    · simpa [coeff,rhs,dot_sub,dot_unit,sub_nonpos] using hl j i
    · cases b <;> simp [coeff,rhs,dot_neg,dot_demand,hd]

theorem zero_ray (v : Var m n → ℚ) (h : ∀ r : Row m n, dot (coeff r) v ≤ 0) : v=0 := by
  have non (k:Var m n) : 0 ≤ v k := by simpa [coeff,dot_neg,dot_unit] using h (.inl k)
  have op (i:Fin m) : v (.inl i)=0 :=
    le_antisymm (by simpa [coeff,dot_unit] using h (.inr (.inl i))) (non _)
  funext k
  cases k with
  | inl i => exact op i
  | inr p =>
    apply le_antisymm _ (non _)
    simpa [coeff,dot_sub,dot_unit,op] using h (.inr (.inr (.inl p)))

def allOpen (i₀ : Fin m) : Var m n → ℚ
  | .inl _ => 1
  | .inr (_,i) => if i=i₀ then 1 else 0

theorem allOpen_feasible (i₀ : Fin m) : feasible (allOpen (n:=n) i₀) := by
  refine ⟨?_,by simp [allOpen],?_,?_⟩
  · rintro (k|⟨j,i⟩) <;> simp [allOpen] <;> split_ifs <;> norm_num
  · intro j i; simp [allOpen]; split_ifs <;> norm_num
  · intro j; simp [allOpen]

def obj (fee : Fin m → ℚ) (d : Fin n → Fin m → ℚ) : Var m n → ℚ
  | .inl i => -fee i
  | .inr (j,i) => -d j i

theorem obj_eq (fee : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (v : Var m n → ℚ) :
    dot (obj fee d) v = -((∑ i, fee i*v (.inl i)) +
      ∑ j, ∑ i, v (.inr (j,i))*d j i) := by
  simp [dot,Fintype.sum_sum_type,Fintype.sum_prod_type,obj,neg_add_rev,mul_comm,add_comm]

end UFL.LPMatrix
