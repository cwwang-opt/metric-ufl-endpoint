import UFL.RegretInput

namespace UFL.Regret
open Finset
variable {m n : ℕ}

/-- Both dimensions have concrete vector storage. Returning a vector here
prevents native arity raising from postponing the inner row until a column read. -/
@[noinline] def matrixStore {V : Type*} (f : Fin n → Fin m → V) : Vector (Vector V m) n :=
  Vector.ofFn (fun j => Vector.ofFn (f j))

@[simp] theorem matrixStore_get {V : Type*} (f : Fin n → Fin m → V) (j : Fin n) (i : Fin m) :
    ((matrixStore f).get j).get i = f j i := by
  change ((Vector.ofFn (fun j => Vector.ofFn (f j)))[j.val])[i.val] = f j i
  simp

@[noinline] def fractionView (x : Vector (Vector ℚ m) n) (y : Fin m → ℚ) : Fraction m n :=
  ⟨fun j i => (x.get j).get i,y⟩

theorem fraction_ext (z z' : Fraction m n) (hx : ∀ j i, z.x j i = z'.x j i)
    (hy : ∀ i, z.y i = z'.y i) : z = z' := by
  cases z with
  | mk x y =>
    cases z' with
    | mk x' y' =>
      have h₁ : x=x' := funext (fun j => funext (hx j))
      have h₂ : y=y' := funext hy
      cases h₁; cases h₂; rfl

/-- Test membership by inspecting the caller's actual list until the first hit. -/
def hit (i : Fin m) : List (Fin m) → Bool × ℕ
  | [] => (false,0)
  | j::js => if i=j then (true,1) else let a := hit i js; (a.1,a.2+1)

theorem hit_spec (i : Fin m) (js : List (Fin m)) :
    ((hit i js).1=true ↔ i ∈ js) ∧ (hit i js).2 ≤ js.length := by
  induction js with
  | nil => simp [hit]
  | cons j js ih =>
    by_cases he : i=j
    · simp [hit,he]
    · simp only [hit,he,ite_false,List.mem_cons, false_or,List.length_cons]
      exact ⟨ih.1,Nat.add_le_add_right ih.2 1⟩

def baseTable (b : Fin n → Fin m) : Fraction m n × ℕ :=
  let js := List.ofFn b
  let seen := cache (fun i => hit i js)
  (fractionView (matrixStore (fun j i => (bit b j i : ℚ)))
    (cache (fun i => if (seen i).1 then 1 else 0)),
    (∑ i, (4*(seen i).2+4)) + 6*(n*m) + 3*n + 4)

theorem baseTable_spec (b : Fin n → Fin m) :
    (baseTable b).1 = integralFraction (univ.image b) b ∧
    (baseTable b).2 ≤ m*(4*n+4)+6*(n*m)+3*n+4 := by
  refine ⟨?_,?_⟩
  · apply fraction_ext
    · intro j i; simp [baseTable,integralFraction,fractionView]
    · intro i
      have h : (hit i (List.ofFn b)).1 = true ↔ i ∈ univ.image b := by
        rw [(hit_spec _ _).1]; simp [List.mem_ofFn]
      simp only [baseTable,integralFraction,fractionView,cache_apply,h]
  · have hh := sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ =>
      Nat.add_le_add_right (Nat.mul_le_mul_left 4 (hit_spec i (List.ofFn b)).2) 4)
    have hk : (∑ i, (4*(hit i (List.ofFn b)).2+4)) ≤ m*(4*n+4) := by simpa using hh
    simp only [baseTable,cache_apply]; omega

def maxPass : List ℕ → ℕ → ℕ × ℕ
  | [],a => (a,0)
  | w::ws,a => let r := maxPass ws (max a w); (r.1,r.2+1)

theorem maxPass_spec (ws : List ℕ) (a : ℕ) :
    (maxPass ws a).1 = max a (ws.toFinset.sup id) ∧ (maxPass ws a).2 = ws.length := by
  induction ws generalizing a with
  | nil => simp [maxPass]
  | cons w ws ih =>
    obtain ⟨h₁,h₂⟩ := ih (max a w)
    simp [maxPass,h₁,h₂,Finset.sup_insert,max_assoc]

def extractMeter (s : Counts m n) (t : ℕ) : Fraction m n × ℕ :=
  let cols := cache (fun i => maxPass (List.ofFn (fun j => s.assigned j i)) (s.opened i))
  (fractionView (matrixStore (fun j i => (s.assigned j i : ℚ)/t))
    (cache (fun i => ((cols i).1 : ℚ)/t)),
    (∑ i, (8*(cols i).2+8)) + 6*(n*m) + 4)

theorem extractMeter_spec (s : Counts m n) (t : ℕ) :
    (extractMeter s t).1 = extract s t ∧
    (extractMeter s t).2 ≤ m*(8*n+8)+6*(n*m)+4 := by
  have hc (i : Fin m) : (maxPass (List.ofFn (fun j => s.assigned j i)) (s.opened i)).1 =
      repaired s i := by
    rw [(maxPass_spec _ _).1]
    unfold repaired
    congr 1
    apply le_antisymm
    · apply Finset.sup_le
      intro k hk
      simp [List.mem_ofFn] at hk
      obtain ⟨j,rfl⟩ := hk
      exact Finset.le_sup (f:=fun j => s.assigned j i) (mem_univ j)
    · apply Finset.sup_le
      intro j _
      apply Finset.le_sup (f:=id)
      exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩)
  refine ⟨?_,?_⟩
  · apply fraction_ext
    · intro j i; simp [extractMeter,extract,fractionView]
    · intro i; simp [extractMeter,extract,fractionView,hc]
  · simp [extractMeter,(maxPass_spec _ _).2]

/-- Sum the actual list of terms, charging one scalar addition per term. -/
def tally : List ℚ → ℚ × ℕ
  | [] => (0,0)
  | x::xs => let r := tally xs; (x+r.1,r.2+1)

theorem tally_spec (xs : List ℚ) : tally xs = (xs.sum,xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tally,ih]

def evalMeter (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (z : Fraction m n) : ℚ × ℕ :=
  let sites := tally (List.ofFn (fun i => f i*z.y i))
  let rows := cache (fun j => tally (List.ofFn (fun i => d j i*z.x j i)))
  let clients := tally (List.ofFn (fun j => (rows j).1))
  (sites.1+clients.1,6*sites.2 + (∑ j,(6*(rows j).2+4)) + 4*clients.2 + 4)

theorem evalMeter_spec (f : Fin m → ℚ) (d : Fin n → Fin m → ℚ) (z : Fraction m n) :
    evalMeter f d z = (fractionalCost f d z,6*m+n*(6*m+4)+4*n+4) := by
  simp [evalMeter,tally_spec,fractionalCost,List.sum_ofFn]

end UFL.Regret
