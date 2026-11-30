import UFL.Complexity

namespace UFL.ScheduleIndex

/-- Upper binary logarithm, with a zero answer at zero and one. -/
def binaryCover (d : Nat) : Nat := if d ≤ 1 then 0 else (d-1).log2+1

theorem binaryCover_le (d k : Nat) : binaryCover d ≤ k ↔ d ≤ 2^k := by
  by_cases hd : d ≤ 1
  · simp only [binaryCover,hd,↓reduceIte,Nat.zero_le,true_iff]
    exact Nat.le_trans hd Nat.one_le_two_pow
  · have hpos : d-1 ≠ 0 := by omega
    simp only [binaryCover,hd,↓reduceIte,Nat.succ_le_iff,Nat.log2_lt hpos]
    omega

theorem cover_minimal (d k : Nat) (hk : d ≤ 2^k) : Complexity.coverExp d ≤ k := by
  induction d with
  | zero => simp [Complexity.coverExp]
  | succ d ih =>
    have prev := ih (Nat.le_trans (Nat.le_succ _) hk)
    rw [Complexity.coverExp]
    split
    · exact prev
    · rename_i h
      have ne : Complexity.coverExp d ≠ k := fun e => h (by simpa only [e] using hk)
      omega

/-- Compiler rewrite for new callers. Earlier compiled constants need the
replacement available when their own bodies are generated. -/
@[csimp] theorem coverExp_binary : Complexity.coverExp = binaryCover := by
  funext d
  exact Nat.le_antisymm (cover_minimal d _ ((binaryCover_le d _).mp (Nat.le_refl _)))
    ((binaryCover_le d _).mpr (Complexity.coverExp_spec d).1)

/-- This call goes through the original public name after the compiler rule. -/
@[noinline] def publicIndex (n : Nat) := Complexity.coverExp n

#guard publicIndex 0 == 0 && publicIndex 1 == 0 && publicIndex 2 == 1
#guard publicIndex 2000000 == 21
#guard publicIndex 2097152 == 21 && publicIndex 2097153 == 22

#print axioms coverExp_binary

end UFL.ScheduleIndex
