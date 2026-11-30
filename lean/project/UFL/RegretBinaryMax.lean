import UFL.RegretBinaryNat

namespace UFL.RegretBinaryMax
open UFL.BinaryWords UFL.BoundaryMeter UFL.RegretBinaryNat

def unitCost (w : ℕ) := w+overhead w

def larger (w a b : ℕ) : Work ℕ :=
  let d := BinaryWords.sub w (encode w a) (encode w b) false
  ⟨if d.carry then b else a,d.cells+overhead w⟩

theorem larger_spec (w a b : ℕ) (ha : a < 2^w) (hb : b < 2^w) :
    (larger w a b).value=max a b ∧ (larger w a b).ticks=unitCost w := by
  let d := BinaryWords.sub w (encode w a) (encode w b) false
  obtain ⟨hm,_,hc⟩ := subtract_or_keep w (encode w a) (encode w b)
    (BinaryWork.encode_length _ _).le (BinaryWork.encode_length _ _).le
  rw [encode_val _ _ ha,encode_val _ _ hb] at hm
  change (d.carry=true ↔ a < b) at hm
  refine ⟨?_,congrArg (·+overhead w) hc⟩
  change (if d.carry then b else a)=max a b
  by_cases h : a < b
  · simp only [hm.mpr h,ite_true,max_eq_right h.le]
  · have hh : d.carry=false := by cases he : d.carry <;> simp_all
    simp only [hh,Bool.false_eq_true,ite_false,max_eq_left (le_of_not_gt h)]

def run (w : ℕ) : List ℕ → ℕ → Work ℕ
  | [], a => ⟨a,0⟩
  | b::bs, a =>
    let t := larger w a b
    let z := run w bs t.value
    ⟨z.value,t.ticks+z.ticks⟩

theorem run_spec (w : ℕ) (xs : List ℕ) (a : ℕ) (ha : a < 2^w) (hx : ∀ b∈xs,b < 2^w) :
    (run w xs a).value=(Regret.maxPass xs a).1 ∧ (run w xs a).ticks=xs.length*unitCost w := by
  induction xs generalizing a with
  | nil => simp [run,Regret.maxPass]
  | cons b bs ih =>
    have hb := hx b (by simp)
    obtain ⟨he,hc⟩ := larger_spec w a b ha hb
    obtain ⟨h₁,h₂⟩ := ih (max a b) (max_lt_iff.mpr ⟨ha,hb⟩) (fun x h => hx x (List.mem_cons_of_mem b h))
    simp only [run,Regret.maxPass,he,hc,h₁,h₂,List.length_cons,Nat.succ_mul,Nat.add_comm,and_self]

end UFL.RegretBinaryMax
