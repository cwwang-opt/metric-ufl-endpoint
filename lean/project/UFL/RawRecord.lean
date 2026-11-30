import UFL.TableStream

/-! Canonicalize decoded signed rational fields with the same binary gcd and
    long division used by the solver. The mathematical normalization is erased. -/
namespace UFL.RawRecord
open UFL.BoundaryMeter UFL.WordStore UFL.BinaryWords UFL.TableStream UFL.RationalWork

theorem fits (xs : Word) : (parse xs).1.natAbs < 2^(xs.length+1) ∧
    (parse xs).2 < 2^(xs.length+1) := by
  cases xs with
  | nil => decide
  | cons sign xs =>
    let k := (xs.length+1)/2
    have bound (ys : List Bool) (h : ys.length ≤ xs.length) : val ys < 2^((sign::xs).length+1) :=
      (val_lt ys).trans_le (Nat.pow_le_pow_right (by decide) (by simp; omega))
    have a := bound (xs.take k) (List.length_take_le' _ _)
    have b := bound (xs.drop k) (by simp)
    cases sign <;> simpa only [parse,RationalStorage.decodeField,k,List.length_cons,
      Bool.false_eq_true,↓reduceIte,Int.natAbs_neg,Int.natAbs_natCast] using And.intro a b

def wordBudget (W : ℕ) := BinaryNormalize.allowance (W+1)+(W+1)+1+8*(W+1)^2

def read (xs : Word) : Work ℚ := by
  let p := parse xs
  let w := xs.length+1
  by_cases h : 0 < p.2
  · let q := signedReduce w p.1 p.2
    let spec := signed_reduce w p.1 p.2 h (fits xs).1 (fits xs).2
    exact ⟨q.pack spec.1,q.cells+8*w^2⟩
  · exact ⟨0,8*w^2⟩

theorem read_cost (xs : Word) : (read xs).ticks ≤ wordBudget xs.length := by
  by_cases h : 0 < (parse xs).2
  · obtain ⟨_,c⟩ := signed_reduce _ _ _ h (fits xs).1 (fits xs).2
    simpa only [read,dif_pos h,wordBudget] using Nat.add_le_add_right c (8*(xs.length+1)^2)
  · simp only [read,dif_neg h,wordBudget]; omega

theorem read_record (q : ℚ) : (read (record q)).value=q := by
  let x := record q
  have a : (parse x).1=q.num := congrArg Prod.fst (parse_record q)
  have b : (parse x).2=q.den := congrArg Prod.snd (parse_record q)
  have h : 0 < (parse x).2 := b.symm ▸ q.den_pos
  change (read x).value=_
  simp only [read,dif_pos h,Fields.pack_eq]
  convert Rat.normalize_self q using 1 <;> congr

#print axioms read_record
end UFL.RawRecord
