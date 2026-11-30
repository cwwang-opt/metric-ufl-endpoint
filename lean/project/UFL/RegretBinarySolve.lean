import UFL.RegretBinaryFinal

namespace UFL.RegretBinarySolve
open UFL.Regret UFL.RegretBinaryStage UFL.RegretBinaryRun UFL.RegretBinaryFinal UFL.ScoreBits
open UFL.ScalarProgram UFL.BoundaryMeter UFL.RegretBinaryExpr
variable {m n : ℕ}

def allowance (m n b : ℕ) :=
  let w := inputWidth m n b
  let T := horizon m n
  let g := b+outputBits m n
  startCost m n b + T*stageCost m n w T + extractCost m n T +
    (m*(4*n+4)+6*(n*m)+3*n+4) + (RegretBinaryExpr.budget g (terms m n+terms m n+1)+1) +
    RationalWork.allowance (budgetBits n b+1)

/-- On a positive budget, compute both candidates and their comparison.
The zero-budget branch returns the baseline before entering the iterative solver. -/
def solve (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (hf : ∀ i,0 ≤ f i) (hd : ∀ j i,0 ≤ d j i)
    (i₀ : Fin m) (b : ℕ) (hfb : ∀ i,Fits (f i) b) (hdb : ∀ j i,Fits (d j i) b) :
    BinaryDecisions.Result (arraySolve f d hf hd i₀) (allowance m n b) := by
  let T := horizon m n
  let μ := charge m n
  let w := inputWidth m n b
  let g := b+outputBits m n
  let P := start f d hf hd i₀ b hfb hdb
  let D := P.value
  have he : D=mkData f d hf hd i₀ := P.correct
  have lb : b ≤ w := by dsimp [w,inputWidth]; omega
  have baseBits : Fits D.B (budgetBits n b) := by
    rw [he]
    exact input_budget_bits f d _ b hfb hdb
  have hB : Fits D.B w := fits_mono baseBits (by dsimp [w,inputWidth]; omega)
  let z := baseTable D.base
  let pos := BinaryDecisions.ltTest (budgetBits n b) 0 D.B (RatHeight.zero_b _) baseBits
  have ze : z.1=integralFraction (Finset.univ.image D.base) D.base := (baseTable_spec D.base).1
  by_cases early : pos.value=false
  · have hz : ¬0 < D.B := by
      have e := pos.correct
      rw [early] at e
      by_contra hp; simp [hp] at e
    have hzero : ¬0 < (mkData f d hf hd i₀).B := he ▸ hz
    have outEq : z.1=Regret.solve f d hf hd i₀ := by rw [ze,he]; simp [Regret.solve,hzero]
    refine ⟨z.1,P.cells+z.2+pos.cells,outEq.trans (arraySolve_eq f d hf hd i₀).symm,?_⟩
    have hp := P.limited
    have hz' : z.2 ≤ m*(4*n+4)+6*(n*m)+3*n+4 := (baseTable_spec D.base).2
    have hpos := pos.limited
    dsimp only [allowance]; change pos.cells ≤ RationalWork.allowance (budgetBits n b+1) at hpos
    omega
  have HD : DataBits D w := ⟨fun i => by rw [he]; exact fits_mono (hfb i) lb,
    fun j i => by rw [he]; exact fits_mono (hdb j i) lb,hB⟩
  have fitInt (v : ℕ) (h : v+1 ≤ w) : intBits v ≤ w :=
    (Nat.add_le_add_right (Nat.log2_le_self _) 1).trans h
  have hμ : Fits (μ:ℚ) w := fits_mono (counter_height μ μ le_rfl) (fitInt _ (by dsimp [w,inputWidth,μ]; omega))
  have ht := fitInt T (by dsimp [w,inputWidth,T]; omega)
  let cnt := RegretBinaryRun.loop D μ w T HD hμ ht T 0 (by simp) zero rfl 0
  obtain ⟨sEq,sWork⟩ := RegretBinaryRun.loop_spec D μ w T HD hμ ht T 0 (by simp) zero rfl 0
  change cnt.value=run D μ T at sEq
  have sw : cnt.ticks ≤ T*stageCost m n w T := by simpa only [zero_add] using sWork
  let c := RegretBinaryFinal.extractBits D μ T cnt.value sEq
  have ce : c.value=candidate D := c.correct.trans (by rw [sEq]; rfl)
  have cf := Regret.extract_bits D μ T
  have zf := integral_bits (Finset.univ.image D.base) D.base g
  have leG : intBits T+intBits T ≤ g := by dsimp [g,outputBits,T]; omega
  have hfc (i) : Fits (f i) g := fits_mono (hfb i) (Nat.le_add_right _ _)
  have hdc (j i) : Fits (d j i) g := fits_mono (hdb j i) (Nat.le_add_right _ _)
  have cL : Leaves g (costExpr f d c.value) := costLeaves f d c.value g hfc hdc
    (fun i => by rw [ce]; exact fits_mono (cf.2 i) leG) (fun j i => by rw [ce]; exact fits_mono (cf.1 j i) leG)
  have zL : Leaves g (costExpr f d z.1) := costLeaves f d z.1 g hfc hdc
    (fun i => by rw [ze]; exact zf.2 i) (fun j i => by rw [ze]; exact zf.1 j i)
  have lengthE : size (.node .flag (costExpr f d c.value) (costExpr f d z.1)) ≤ terms m n+terms m n+1 :=
    Nat.add_le_add_right (Nat.add_le_add (cost_spec f d c.value).2 (cost_spec f d z.1).2) 1
  let comp := flag g _ _ _ cL zL lengthE
  obtain ⟨compEq,compW⟩ := flag_spec g _ _ _ cL zL lengthE
  change comp.value=_ at compEq
  rw [(cost_spec f d c.value).1,(cost_spec f d z.1).1] at compEq
  let out := if pos.value && comp.value then c.value else z.1
  have outEq : out=Regret.solve f d hf hd i₀ := by
    change (if pos.value && comp.value then c.value else z.1)=_
    rw [pos.correct,compEq,ce,ze,he]
    unfold Regret.solve
    split <;> simp_all
  refine ⟨out,P.cells+cnt.ticks+c.cells+z.2+comp.ticks+pos.cells,
    outEq.trans (arraySolve_eq f d hf hd i₀).symm,?_⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add P.limited sw) c.limited) (baseTable_spec D.base).2) compW) pos.limited

theorem solve_spec (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (hf : ∀ i,0 ≤ f i) (hd : ∀ j i,0 ≤ d j i)
    (i₀ : Fin m) (b : ℕ) (hfb : ∀ i,Fits (f i) b) (hdb : ∀ j i,Fits (d j i) b) :
    let r := solve f d hf hd i₀ b hfb hdb
    r.value=arraySolve f d hf hd i₀ ∧ r.cells ≤ allowance m n b :=
  ⟨(solve f d hf hd i₀ b hfb hdb).correct,(solve f d hf hd i₀ b hfb hdb).limited⟩

end UFL.RegretBinarySolve
