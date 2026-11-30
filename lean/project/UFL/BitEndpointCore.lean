import UFL.MeasuredPolynomial
import UFL.BinaryDecisions

/-! Transport the output of the binary implementation to the verified metric
    objective. All witnesses used in these lemmas are erased. -/
namespace UFL.BitEndpointCore
open UFL.DensePipeline UFL.DenseEndpoint UFL.ExecPipeline UFL.RationalProblem
variable {m n : ℕ}

theorem valid (p : Instance m n) (i : Fin m) (z : Regret.Fraction m n)
    (hz : z=Regret.arraySolve p.fee p.d p.fee0 p.d0 i) :
    LPMatrix.feasible (EndToEnd.vector z) := by
  rw [hz]
  exact EndToEnd.feasible_vector (EndToEnd.input_spec p i).1

theorem openings (p : Instance m n) (i : Fin m) (z : Regret.Fraction m n)
    (hz : z=Regret.arraySolve p.fee p.d p.fee0 p.d0 i) :
    ∀ j,ScoreBits.Fits ((EndToEnd.vector z) (.inl j)) (Regret.outputBits m n) := by
  rw [hz,Regret.arraySolve_eq]
  exact (Regret.solve_bits p.fee p.d p.fee0 p.d0 i).2

theorem output_identity (p : Instance m n) (hm : 0 < m) (hn : 0 < n)
    (z : Regret.Fraction m n) (hz : z=Regret.arraySolve p.fee p.d p.fee0 p.d0 ⟨0,hm⟩)
    (hv : LPMatrix.feasible (EndToEnd.vector z)) (P : Prepared p (EndToEnd.vector z))
    (hP : P=prepare p (EndToEnd.vector z) hv hm hn) :
    pack (solution p (scan p P hm))=pack (EndToEnd.algorithm p (Or.inr hm)) := by
  subst P
  subst z
  simp only [EndToEnd.algorithm,ExecPipeline.solve,dif_neg (Nat.ne_of_gt hn)]

theorem merge_limit {x y A B p q b : ℕ} (hx : x≤A*(b+1)^p) (hy : y≤B*(b+1)^q) :
    x+y≤(A+B)*(b+1)^max p q := by
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (hx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.le_max_left _ _))))
    (hy.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.le_max_right _ _))))

theorem cost (t : Table m n) (h : n=0 ∨ 0 < m) (o : Output m n)
    (e : o=pack (EndToEnd.algorithm t.problem h)) :
    DenseEndpoint.solve t=some o ∧ ∀ (O : Finset (Fin m)) (a : Fin n → Fin m),
      (∀ j,a j∈O) → (objective t.problem o.view:ℝ) ≤
        EndpointConstant.rho*(Regret.integralCost t.problem.fee t.problem.d O a:ℝ) := by
  rw [e]
  refine ⟨by simp only [DenseEndpoint.solve,dif_pos h],?_⟩
  intro O a ha
  rw [pack_view]
  exact EndToEnd.endpoint t.problem h O a ha

end UFL.BitEndpointCore
