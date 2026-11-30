import UFL.ScheduleIndex
import UFL.PrepParams

namespace UFL.ScheduleExample
open UFL.Complexity

def reference (m u : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ⟨exponent m u,grid m u,rounds m u,precisionBits m u⟩

def indexed (ceilLog : ℕ → ℕ) (m u : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let k := ceilLog (100*m*u)+5
  let a := 2^k
  let h := 4*k
  let d := 100*u*(m+2)*(h+1)
  let t := h*d
  ⟨k,a*a,t,ceilLog (1200*u*(h+1)+100*u*(t+1))⟩

theorem fast (m u : ℕ) : reference m u=indexed ScheduleIndex.binaryCover m u :=
  (show reference m u=indexed coverExp m u from rfl).trans
    (congrArg (fun f ↦ indexed f m u) ScheduleIndex.coverExp_binary)

/-- The reference schedule already has this many grid points and rounds on a
    single-site input. This calculation does not execute the rounding loop. -/
theorem one_site : reference 1 (PrepParams.inverse 1)=⟨26,4503599627370496,65520000000,57⟩ :=
  (fast 1 (PrepParams.inverse 1)).trans (by decide +kernel)

#print axioms one_site
end UFL.ScheduleExample
