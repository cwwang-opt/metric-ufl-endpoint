import UFL.PrepParams

namespace UFL.ExecSeedScale

theorem cast_tol (m : ℕ) :
    ((1/(PrepParams.inverse m:ℚ):ℚ):ℝ)=1/(10000*((m:ℝ)+1)) := by
  simp [PrepParams.inverse]

theorem tolerances (m : ℕ) :
    let u := ((1/(PrepParams.inverse m:ℚ):ℚ):ℝ)
    0 ≤ u ∧ u ≤ 1/10 ∧ 10*u=(1/1000)/((m+1:ℕ):ℝ) := by
  dsimp only
  rw [cast_tol]
  have hm : 0 < (m:ℝ)+1 := by positivity
  have hd : (10:ℝ) ≤ 10000*((m:ℝ)+1) := by
    nlinarith only [Nat.cast_nonneg (α:=ℝ) m]
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) hd,?_⟩
  push_cast
  field_simp [hm.ne'] <;> ring

end UFL.ExecSeedScale
