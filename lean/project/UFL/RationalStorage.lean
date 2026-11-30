import UFL.WordAddresses
import UFL.RationalTreeCost

/-! Fixed-width physical fields used in a delimited binary data store. The
    sign, absolute numerator and denominator determine the original rational. -/
namespace UFL.RationalStorage
open UFL.BinaryWords UFL.BinaryWork UFL.WordStore

def encodeField (w : ℕ) (q : ℚ) : Word :=
  decide (q.num < 0) :: (encode w q.num.natAbs ++ encode w q.den)

def decodeField (w : ℕ) : Word → ℤ × ℕ
  | [] => (0,0)
  | sign::xs =>
    let a := val (xs.take w)
    (if sign then -(a:ℤ) else (a:ℤ),val (xs.drop w))

private theorem signed_magnitude (v : ℤ) :
    (if decide (v < 0) then -(v.natAbs:ℤ) else (v.natAbs:ℤ))=v := by
  cases v <;> simp <;> omega

theorem width (w : ℕ) (q : ℚ) : (encodeField w q).length=2*w+1 := by
  simp only [encodeField,List.length_cons,List.length_append,encode_length]
  omega

theorem recover (w : ℕ) (q : ℚ) (h : RationalWork.Fits q w) :
    decodeField w (encodeField w q)=(q.num,q.den) := by
  have a := encode_length w q.num.natAbs
  simp only [encodeField,decodeField,List.take_left' a,List.drop_left' a,encode_val _ _ h.1,
    encode_val _ _ h.2,signed_magnitude]

theorem faithful (H : ℕ) {q r : ℚ} (hq : ScoreBits.Fits q H) (hr : ScoreBits.Fits r H) :
    encodeField (H+1) q=encodeField (H+1) r ↔ q=r := by
  refine ⟨?_,fun e => congrArg (encodeField _) e⟩
  intro e
  have hh := congrArg (decodeField (H+1)) e
  rw [recover _ _ (RationalTreeCost.strict_fits hq),recover _ _ (RationalTreeCost.strict_fits hr)] at hh
  exact Rat.ext (congrArg Prod.fst hh) (congrArg Prod.snd hh)

#print axioms recover
end UFL.RationalStorage
