import UFL.RationalProblem

/-! Binary rational tables and finite, executable validation of their promises. -/

namespace UFL.DensePipeline
open UFL.LPMatrix

structure Table (m n : ℕ) where
  fees : Vector ℚ m
  distances : Vector (Vector ℚ m) n
  fees_nonneg : ∀ i,0 ≤ fees.get i
  dist_nonneg : ∀ j i,0 ≤ (distances.get j).get i
  triangle : ∀ j k i h,(distances.get j).get i ≤
    (distances.get j).get h+(distances.get k).get h+(distances.get k).get i

def Table.problem {m n : ℕ} (t : Table m n) : RationalProblem.Instance m n :=
  ⟨t.fees.get,fun j ↦ (t.distances.get j).get,t.fees_nonneg,t.dist_nonneg,t.triangle⟩

def readLP {m n : ℕ} (a : Vector ℚ (nv m n)) : Var m n → ℚ :=
  fun k ↦ a.get (varIndex m n k)

structure Raw (m n : ℕ) where
  fees : Vector ℚ m
  distances : Vector (Vector ℚ m) n
  fractional : Vector ℚ (nv m n)

def Valid {m n : ℕ} (r : Raw m n) : Prop :=
  (∀ i,0 ≤ r.fees.get i) ∧ (∀ j i,0 ≤ (r.distances.get j).get i) ∧
  (∀ j k i h,(r.distances.get j).get i ≤
    (r.distances.get j).get h+(r.distances.get k).get h+(r.distances.get k).get i) ∧
  feasible (readLP (m:=m) (n:=n) r.fractional)

instance {m n : ℕ} (r : Raw m n) : Decidable (Valid r) := by
  unfold Valid feasible
  infer_instance

def Raw.table {m n : ℕ} (r : Raw m n) (h : Valid r) : Table m n :=
  ⟨r.fees,r.distances,h.1,h.2.1,h.2.2.1⟩

#guard decide (Valid (⟨Vector.replicate 1 0,Vector.replicate 0 (Vector.replicate 1 0),
  Vector.replicate (nv 1 0) 0⟩ : Raw 1 0))
#guard !decide (Valid (⟨Vector.replicate 1 0,Vector.replicate 1 (Vector.replicate 1 0),
  Vector.replicate (nv 1 1) 0⟩ : Raw 1 1))

end UFL.DensePipeline
