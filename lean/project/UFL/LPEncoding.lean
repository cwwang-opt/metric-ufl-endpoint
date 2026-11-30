import UFL.LPMatrix

namespace UFL.LPMatrix
open Finset Matrix
variable {m n : ℕ}

def nv (m n : ℕ) := m+n*m
def nr (m n : ℕ) := nv m n + (m+(n*m+n*2))

def varIndex (m n : ℕ) : Var m n ≃ Fin (nv m n) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def rowIndex (m n : ℕ) : Row m n ≃ Fin (nr m n) :=
  let last := ((Equiv.prodCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans finProdFinEquiv)
  let tail := (Equiv.sumCongr finProdFinEquiv last).trans finSumFinEquiv
  let middle := (Equiv.sumCongr (Equiv.refl (Fin m)) tail).trans finSumFinEquiv
  (Equiv.sumCongr (varIndex m n) middle).trans finSumFinEquiv

def matrix (m n : ℕ) : Matrix (Fin (nr m n)) (Fin (nv m n)) ℚ :=
  fun r i => coeff ((rowIndex m n).symm r) ((varIndex m n).symm i)
def bound (m n : ℕ) : Fin (nr m n) → ℚ := rhs ∘ (rowIndex m n).symm
def objective (fee : Fin m → ℚ) (d : Fin n → Fin m → ℚ) := obj fee d ∘ (varIndex m n).symm
def unpack (v : Fin (nv m n) → ℚ) : Var m n → ℚ := v ∘ varIndex m n
def pack (v : Var m n → ℚ) : Fin (nv m n) → ℚ := v ∘ (varIndex m n).symm

theorem unpack_pack (v : Var m n → ℚ) : unpack (pack v) = v := by
  funext i; simp [unpack,pack]

theorem row_dot (v : Fin (nv m n) → ℚ) (r : Row m n) :
    (matrix m n *ᵥ v) (rowIndex m n r) = dot (coeff r) (unpack v) := by
  simp only [matrix,mulVec,dotProduct,dot,unpack,Function.comp_apply,Equiv.symm_apply_apply]
  simpa only [Equiv.apply_symm_apply] using
    ((varIndex m n).symm.sum_comp (fun i => coeff r i*v (varIndex m n i)))

theorem vec_iff (v : Fin (nv m n) → ℚ) :
    matrix m n *ᵥ v ≤ bound m n ↔ feasible (unpack v) := by
  rw [← matrix_iff]
  constructor
  · intro h r
    simpa [row_dot,bound] using h (rowIndex m n r)
  · intro h r
    obtain ⟨r,rfl⟩ := (rowIndex m n).surjective r
    simpa [row_dot,bound] using h r

theorem no_ray (v : Fin (nv m n) → ℚ) (hv : matrix m n *ᵥ v ≤ 0) : v=0 := by
  have hz : unpack v=0 := zero_ray _ (fun r => by simpa only [row_dot,Pi.zero_apply] using hv (rowIndex m n r))
  funext i
  obtain ⟨j,rfl⟩ := (varIndex m n).surjective i
  exact congrFun hz j

theorem obj_dot (fee : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (v : Fin (nv m n) → ℚ) :
    objective fee d ⬝ᵥ v = dot (obj fee d) (unpack v) := by
  unfold objective dotProduct dot unpack
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
    ((varIndex m n).symm.sum_comp (fun i => obj fee d i * v (varIndex m n i)))

end UFL.LPMatrix
