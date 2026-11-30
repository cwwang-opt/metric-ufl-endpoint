import UFL.RationalPrimitives
import UFL.BoundaryRanks
import UFL.RegretScan

namespace UFL.BinaryFrontScan
open UFL.BoundaryMeter UFL.ScoreBits
variable {I : Type*}

private theorem strict {q : ℚ} {w : ℕ} (hq : Fits q w) : RationalWork.Fits q (w+1) := by
  have hp : 2^w < 2^(w+1) := by rw [pow_succ]; have := Nat.two_pow_pos w; omega
  exact ⟨hq.1.trans_lt hp,hq.2.trans_lt hp⟩

def pair (w : ℕ) (x y : ℚ) (a b : ℕ) (_hx : Fits x w) (_hy : Fits y w) : Work Bool :=
  if a < b then
    let q := RationalPrimitives.compare (w+1) x y
    ⟨q.1,q.2+1⟩
  else
    let q := RationalPrimitives.compare (w+1) y x
    ⟨!q.1,q.2+1⟩

theorem pair_spec (w : ℕ) (x y : ℚ) (a b : ℕ) (hx : Fits x w) (hy : Fits y w) :
    (pair w x y a b hx hy).value=decide (toLex (x,a)<toLex (y,b)) ∧
    (pair w x y a b hx hy).ticks ≤ RationalWork.allowance (w+1)+1 := by
  by_cases h : a < b
  · have he : toLex (x,a)<toLex (y,b) ↔ x≤y := by
      rw [Prod.Lex.toLex_lt_toLex]
      change x<y ∨ x=y ∧ a<b ↔ x≤y
      constructor
      · rintro (hxy|⟨he,_⟩); exact hxy.le; exact he.le
      · intro hxy; exact (lt_or_eq_of_le hxy).elim Or.inl (fun he => Or.inr ⟨he,h⟩)
    have hh := RationalPrimitives.comparison (w+1) x y (strict hx) (strict hy)
    simpa only [pair,if_pos h,he] using And.intro hh.1 (Nat.add_le_add_right hh.2 1)
  · have he : toLex (x,a)<toLex (y,b) ↔ x<y := by simp [Prod.Lex.toLex_lt_toLex,h]
    have hh := RationalPrimitives.comparison (w+1) y x (strict hy) (strict hx)
    have hb : (!(RationalPrimitives.compare (w+1) y x).1)=decide (x<y) := by
      rw [hh.1]; by_cases hxy : x<y <;> simp_all
    simpa only [pair,if_neg h,he] using And.intro hb (Nat.add_le_add_right hh.2 1)

def scan (admit : I → Work Bool) (less : I → I → Work Bool) : List I → I → Work I
  | [], a => ⟨a,0⟩
  | x::xs, a =>
    let h := admit x
    let t := if h.value then less x a else ⟨false,0⟩
    let r := scan admit less xs (if t.value then x else a)
    ⟨r.value,h.ticks+t.ticks+r.ticks⟩

theorem scan_spec {K : Type*} [LinearOrder K] (rank : I → K) (ok : I → Bool)
    (admit : I → Work Bool) (less : I → I → Work Bool) (A B : ℕ)
    (ha : ∀ i,(admit i).value=ok i ∧ (admit i).ticks≤A)
    (hl : ∀ i j,(less i j).value=decide (rank i<rank j) ∧ (less i j).ticks≤B)
    (xs : List I) (a : I) :
    (scan admit less xs a).value=(Regret.scan ok rank xs a).1 ∧
      (scan admit less xs a).ticks≤xs.length*(A+B) := by
  induction xs generalizing a with
  | nil => simp [scan,Regret.scan]
  | cons x xs ih =>
    obtain ⟨h₁,h₂⟩ := ha x
    obtain ⟨h₃,h₄⟩ := hl x a
    by_cases h : ok x=true
    · let next := if rank x<rank a then x else a
      obtain ⟨he,hb⟩ := ih next
      dsimp only [next] at he hb
      simp only [scan,Regret.scan,h₁,h,ite_true,h₃,Bool.true_and,decide_eq_true_eq,List.length_cons,Nat.succ_mul]
      exact ⟨he,by omega⟩
    · have hf : ok x=false := by cases hh : ok x <;> simp_all
      obtain ⟨he,hb⟩ := ih a
      simp only [scan,Regret.scan,h₁,hf,Bool.false_eq_true,ite_false,Bool.false_and,List.length_cons,
        Nat.succ_mul,Nat.add_zero]
      exact ⟨he,by omega⟩

theorem all_least {K : Type*} [LinearOrder K] (rank : I → K) (xs : List I) (a : I) :
    (Regret.scan (fun _ => true) rank xs a).1=(BoundaryRanks.least rank a xs).value := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [Regret.scan,BoundaryRanks.least,BoundaryMeter.call,
      Bool.true_and,decide_eq_true_eq]; exact ih _

def choose (w : ℕ) (f : I → ℚ) (hf : ∀ i,Fits (f i) w) (idx : I → ℕ) (hi : Function.Injective idx)
    (A : Finset I) (hA : A.Nonempty) : Work I :=
  let xs := BoundaryRanks.items idx hi A
  scan (fun _ => ⟨true,0⟩) (fun i j => pair w (f i) (f j) (idx i) (idx j) (hf i) (hf j))
    xs (xs.head (BoundaryRanks.items_ne idx hi A hA))

theorem choose_spec [DecidableEq I] (w : ℕ) (f : I → ℚ) (hf : ∀ i,Fits (f i) w)
    (idx : I → ℕ) (hi : Function.Injective idx) (A : Finset I) (hA : A.Nonempty) :
    (choose w f hf idx hi A hA).value=ExecSelect.argmin f idx hi A hA ∧
    (choose w f hf idx hi A hA).ticks ≤ A.card*(RationalWork.allowance (w+1)+1) := by
  let xs := BoundaryRanks.items idx hi A
  let a := xs.head (BoundaryRanks.items_ne idx hi A hA)
  let rank := ExecSelect.key f idx
  obtain ⟨he,hb⟩ := scan_spec rank (fun _ => true) (fun _ => ⟨true,0⟩)
    (fun i j => pair w (f i) (f j) (idx i) (idx j) (hf i) (hf j)) 0
    (RationalWork.allowance (w+1)+1) (fun _ => ⟨rfl,le_rfl⟩)
    (fun i j => pair_spec w (f i) (f j) (idx i) (idx j) (hf i) (hf j)) xs a
  change (choose w f hf idx hi A hA).value=_ at he
  rw [all_least] at he
  refine ⟨he.trans (BoundaryRanks.choose_eq f idx hi A hA),?_⟩
  simpa only [choose,xs,a,zero_add,BoundaryRanks.items_length] using hb

theorem prefix_spec [DecidableEq I] (w : ℕ) (f : I → ℚ) (hf : ∀ i,Fits (f i) w)
    (idx : I → ℕ) (hi : Function.Injective idx) (k : ℕ) (A : Finset I) :
    let z := prefixRun (choose w f hf idx hi) k A
    z.value=ExecSelect.firstK f idx hi k A ∧ z.ticks≤k*(A.card*(RationalWork.allowance (w+1)+1)) := by
  refine ⟨prefix_value f idx hi _ (fun B h => (choose_spec w f hf idx hi B h).1) k A,
    prefix_budget _ k _ A ?_⟩
  intro B hs h
  exact (choose_spec w f hf idx hi B h).2.trans (Nat.mul_le_mul_right _ (Finset.card_le_card hs))

end UFL.BinaryFrontScan
