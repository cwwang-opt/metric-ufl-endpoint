import UFL.CompiledClock
import UFL.BinaryDecisions

/-! Materialize eight linked physical clock evaluations once per round. -/
namespace UFL.ClockBundle
open UFL.ScalarProgram UFL.ScoreBits UFL.RatHeight UFL.BinaryDecisions
open UFL.Precision UFL.ClockCoefficients UFL.ClockBits

def inputWidth (n T M b : ℕ) := n+M+T*seriesBits n b+coeffBits n (T*seriesBits n b)+T*(b+1)+2*b+20
def callBudget (n T u : ℕ) := CompiledClock.lengthBound n T*perGate (CompiledClock.lengthBound n T*(u+1))

def call (k : CompiledClock.Kind) (n r T u : ℕ) (x : ℚ) (hx : Fits x u) (hr : r ≤ T) (hu : n+3 ≤ u) :
    Result (CompiledClock.specification k n r x) (callBudget n T u) :=
  let e := CompiledClock.program k n r x
  let L := CompiledClock.lengthBound n T
  have hl : size e ≤ L := (CompiledClock.program_size k n r x).trans (by unfold L CompiledClock.lengthBound; gcongr)
  let out := execute u (L*(u+1)) e (CompiledClock.program_leaves k n r u x hx hu) (Nat.mul_le_mul_right _ hl)
  ⟨out.value,out.cells,out.correct.trans (CompiledClock.program_value k n r x),
    (execute_cost _ _ _ _ _).trans (Nat.mul_le_mul_right _ hl)⟩

structure Bundle (n T r M b : ℕ) (s : ℚ) where
  nowK : ℚ
  nowB : ℚ
  P : ℚ
  nextK : ℚ
  nextB : ℚ
  discount : ℚ
  cells : ℕ
  correct : nowK=intercept n (clockRat n r s) ∧ nowB=ClockCoefficients.slope n (clockRat n r s) ∧
    P=taper n (clockRat n r s) ∧ nextK=intercept n (clockRat n (r+1) s) ∧
    nextB=ClockCoefficients.slope n (clockRat n (r+1) s) ∧ discount=(1-s)^(T-(r+1))
  limited : cells ≤ 8*callBudget n T (inputWidth n T M b)

def build (n T r M b : ℕ) (s : ℚ) (hs : Fits s b) (hr : r+1 ≤ T) : Bundle n T r M b s :=
  let u := inputWidth n T M b
  have hu : n+3 ≤ u := by unfold u inputWidth; omega
  have hs' : Fits s u := fits_mono hs (by unfold u inputWidth; omega)
  let now := call .clock n r T u s hs' (by omega) hu
  let next := call .clock n (r+1) T u s hs' hr hu
  have hclk (k : ℕ) (hk : k ≤ T) : Fits (clockRat n k s) u :=
    fits_mono (clock_fits n k b s hs) ((Nat.mul_le_mul_right _ hk).trans (by unfold u inputWidth; omega))
  have hnow : Fits now.value u := now.correct.symm ▸ hclk r (by omega)
  have hnext : Fits next.value u := next.correct.symm ▸ hclk (r+1) hr
  let a := call .intercept n 0 T u now.value hnow (Nat.zero_le _) hu
  let b₀ := call .slope n 0 T u now.value hnow (Nat.zero_le _) hu
  let p := call .taper n 0 T u now.value hnow (Nat.zero_le _) hu
  let an := call .intercept n 0 T u next.value hnext (Nat.zero_le _) hu
  let bn := call .slope n 0 T u next.value hnext (Nat.zero_le _) hu
  let d := call .discount n (T-(r+1)) T u s hs' (Nat.sub_le _ _) hu
  ⟨a.value,b₀.value,p.value,an.value,bn.value,d.value,now.cells+next.cells+a.cells+b₀.cells+p.cells+an.cells+bn.cells+d.cells,
    by simp only [a.correct,b₀.correct,p.correct,an.correct,bn.correct,d.correct,now.correct,next.correct,
                   CompiledClock.specification,and_self],
    by have := now.limited; have := next.limited; have := a.limited; have := b₀.limited
       have := p.limited; have := an.limited; have := bn.limited; have := d.limited
       change _ ≤ 8*callBudget n T u; omega⟩

theorem build_spec (n T r M b : ℕ) (s : ℚ) (hs : Fits s b) (hr : r+1 ≤ T) :
    let q := build n T r M b s hs hr
    let c := clockRat n r s
    let cn := clockRat n (r+1) s
    q.nowK=intercept n c ∧ q.nowB=ClockCoefficients.slope n c ∧ q.P=taper n c ∧
      q.nextK=intercept n cn ∧ q.nextB=ClockCoefficients.slope n cn ∧ q.discount=(1-s)^(T-(r+1)) ∧
      q.cells ≤ 8*callBudget n T (inputWidth n T M b) := by
  let q := build n T r M b s hs hr
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := q.correct
  exact ⟨h1,h2,h3,h4,h5,h6,q.limited⟩

end UFL.ClockBundle
