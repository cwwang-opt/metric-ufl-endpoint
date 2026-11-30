import UFL.ArrayChooser

/-! Profile pivot and adaptive bit search by evaluating the actual row formula.
    The counter adds the operations in each concrete queried objective. -/
namespace UFL.ScoreWork
open UFL.Controller UFL.RunCounts UFL.StepCounts UFL.ArrayChooser

def evaluate (p : Data N J) (z : Option (Fin N)) (v : DeRand.Vector N) : Measured :=
  stage (p.baseFee z) p.fees (p.rows z) v

def pivotStep (p : Data N J) (a c : Option (Fin N)) : Option (Fin N) × ℕ :=
  if 0 < p.probability c then
    if p.probability a ≤ 0 then (c,0)
    else let u := evaluate p a (p.remaining a); let v := evaluate p c (p.remaining c)
         (if v.value<u.value then c else a, u.ops+v.ops)
  else (a,0)

theorem pivot_step_spec (p : Data N J) (a c : Option (Fin N)) :
    (pivotStep p a c).1=p.improve a c ∧ (pivotStep p a c).2≤2*scoreCost N J N := by
  have h := score_measure p a (p.remaining a)
  have hc := score_measure p c (p.remaining c)
  by_cases h₁ : 0<p.probability c <;> by_cases h₂ : p.probability a ≤ 0 <;>
    simp only [pivotStep,Data.improve,Data.score,evaluate,h₁,h₂,h.1,hc.1,
      if_true,if_false,true_and,false_and,true_or,false_or,le_refl,Nat.zero_le,true_and,
      Prod.fst,Prod.snd]
  all_goals omega

def pivots (p : Data N J) (a : Option (Fin N)) : List (Fin N) → Option (Fin N) × ℕ
  | [] => (a,0)
  | i::is => let v := pivotStep p a (some i); let t := pivots p v.1 is; (t.1,v.2+t.2)

theorem pivots_spec (p : Data N J) (is : List (Fin N)) (a : Option (Fin N)) :
    (pivots p a is).1=is.foldl (fun x i ↦ p.improve x (some i)) a ∧
      (pivots p a is).2 ≤ is.length*(2*scoreCost N J N) := by
  induction is generalizing a with
  | nil => simp [pivots]
  | cons i is ih =>
    have hu := pivot_step_spec p a (some i)
    have ht := ih (pivotStep p a (some i)).1
    constructor
    · change (pivots p (pivotStep p a (some i)).1 is).1=_
      rw [ht.1,hu.1]; rfl
    · simpa [pivots,Nat.add_mul,Nat.add_comm] using Nat.add_le_add hu.2 ht.2

def trials (G : DeRand.Vector N → Measured) : List (Fin N) → Vector ℚ N → Vector ℚ N × ℕ
  | [],v => (v,0)
  | i::is,v =>
    let x := G (DeRand.setAt (read v) i 0)
    let y := G (DeRand.setAt (read v) i 1)
    let b := DeRand.selectBool (read v i) x.value y.value
    let t := trials G is (v.set i.val (DeRand.bitVal b))
    (t.1,(x.ops+y.ops)+t.2)

theorem trial_spec (G : DeRand.Vector N → Measured) (k : ℕ) (hk : ∀ v, (G v).ops≤k)
    (is : List (Fin N)) (v : Vector ℚ N) :
    (trials G is v).1 = (fixBits (fun u ↦ (G u).value) is v).1 ∧
      (trials G is v).2 ≤ is.length*(2*k) := by
  induction is generalizing v with
  | nil => simp [trials,fixBits]
  | cons i is ih =>
    let x := G (DeRand.setAt (read v) i 0)
    let y := G (DeRand.setAt (read v) i 1)
    let b := DeRand.selectBool (read v i) x.value y.value
    have h := ih (v.set i.val (DeRand.bitVal b))
    constructor
    · exact h.1
    · have hc : x.ops+y.ops≤2*k := by
        have a := hk (DeRand.setAt (read v) i 0); have c := hk (DeRand.setAt (read v) i 1)
        dsimp [x,y]; omega
      change x.ops+y.ops+(trials G is (v.set i.val (DeRand.bitVal b))).2 ≤ (is.length+1)*(2*k)
      rw [Nat.add_mul,Nat.one_mul,Nat.add_comm (is.length*_)]
      exact Nat.add_le_add hc h.2

def choice (p : Data N J) : Selection N :=
  let z := pivots p none (List.finRange N)
  let v := trials (evaluate p z.1) (List.finRange N) (Vector.ofFn (p.remaining z.1))
  ⟨z.1,v.1,z.2+v.2⟩

theorem choice_spec (p : Data N J) :
    (choice p).view=p.choose ∧ (choice p).calls≤4*N*scoreCost N J N := by
  let z := (pivots p none (List.finRange N)).1
  let v := Vector.ofFn (p.remaining z)
  have hp := pivots_spec p (List.finRange N) none
  have hz : z=p.pivot := hp.1
  have hu := trial_spec (evaluate p z) _ (fun u ↦ (score_measure p z u).2) (List.finRange N) v
  have he : (fun u ↦ (evaluate p z u).value) = (p.source z).value :=
    funext fun u ↦ (score_measure p z u).1
  have hh := (fix_spec (p.source z).value (List.finRange N) v).1
  constructor
  · change (z,read (trials (evaluate p z) (List.finRange N) v).1)=p.choose
    rw [hu.1,he,hh,read_ofFn]
    rw [hz]; rfl
  · change (pivots p none (List.finRange N)).2 + (trials (evaluate p z) (List.finRange N) v).2 ≤ _
    have h := Nat.add_le_add hp.2 hu.2
    simpa [List.length_finRange] using h.trans_eq (by simp [List.length_finRange]; ring)

end UFL.ScoreWork
