import Std

/-!
# Executable conditional expectations for independent rational Bernoulli bits

The production oracle evaluates a list of constant, linear and quadratic terms.
The exponential-size product-law evaluator is a specification used in the proofs.
An erasure can be encoded by its complementary survival bit.
-/

namespace UFL.DeRand

abbrev Vector (n : Nat) := Fin n → Rat
def setAt (v : Vector n) (k : Fin n) (a : Rat) : Vector n :=
  fun i ↦ if i = k then a else v i
def IsBit (a : Rat) : Prop := a = 0 ∨ a = 1
def Vertex (v : Vector n) : Prop := ∀ i, IsBit (v i)
def Valid (v : Vector n) : Prop := ∀ i, 0 ≤ v i ∧ v i ≤ 1
def Compatible (p v : Vector n) : Prop :=
  ∀ i, (p i = 0 → v i = 0) ∧ (p i = 1 → v i = 1)
def mix (p l r : Rat) : Rat := (1 - p) * l + p * r

theorem mix_constant (p a : Rat) : mix p a a = a := by unfold mix; grind
theorem mix_add (p a b c d : Rat) :
    mix p (a + b) (c + d) = mix p a c + mix p b d := by unfold mix; grind
theorem mix_mono {p a b c d : Rat} (hp : 0 ≤ p) (hp' : p ≤ 1) (h₀ : a ≤ c)
    (h₁ : b ≤ d) : mix p a b ≤ mix p c d := by
  have hq : 0 ≤ 1 - p := by grind
  have ha : 0 ≤ c-a := by grind
  have hb : 0 ≤ d-b := by grind
  have hL := Rat.mul_nonneg hq ha
  have hR := Rat.mul_nonneg hp hb
  unfold mix
  grind

inductive Atom (n : Nat) where
  | constant
  | one (i : Fin n)
  | two (i j : Fin n)

/-- Repeated indices use E[X²]=E[X]; distinct indices use independence. -/
def atomValue (v : Vector n) : Atom n → Rat
  | .constant => 1
  | .one i => v i
  | .two i j => if i = j then v i else v i * v j

structure Term (n : Nat) where
  factor : Rat
  atom : Atom n

def forecast (v : Vector n) : List (Term n) → Rat
  | [] => 0
  | t :: ts => t.factor * atomValue v t.atom + forecast v ts

theorem atom_interpolates (v : Vector n) (k : Fin n) (a : Atom n) :
    mix (v k) (atomValue (setAt v k 0) a) (atomValue (setAt v k 1) a) =
      atomValue v a := by
  cases a with
  | constant => exact mix_constant _ _
  | one i =>
    by_cases hi : i = k
    · subst i; simp [atomValue, setAt, mix, Rat.zero_add]
    · simp [atomValue, setAt, hi, mix_constant]
  | two i j =>
    by_cases hij : i = j
    · subst j
      by_cases hi : i = k
      · subst i; simp [atomValue, setAt, mix, Rat.zero_add]
      · simp [atomValue, setAt, hi, mix_constant]
    · by_cases hi : i = k
      · subst i
        have hj : j ≠ k := Ne.symm hij
        simp [atomValue, hij, setAt, hj, mix, Rat.zero_add]
      · by_cases hj : j = k
        · subst j; simp [atomValue, hi, setAt, mix, Rat.mul_comm, Rat.zero_add]
        · simp [atomValue, hij, setAt, hi, hj, mix_constant]

theorem forecast_interpolates (v : Vector n) (k : Fin n) (ts : List (Term n)) :
    mix (v k) (forecast (setAt v k 0) ts) (forecast (setAt v k 1) ts) = forecast v ts := by
  induction ts with
  | nil => exact mix_constant _ _
  | cons t ts ih =>
    have ha := atom_interpolates v k t.atom
    simp only [forecast, mix_add, ih]
    unfold mix at ha ⊢
    grind

/-- Expectation under the independent Bernoullis in `todo`. Fixing a coordinate
    sets its probability to 0 or 1. In particular repeated indices are harmless. -/
def productMean (F : Vector n → Rat) : List (Fin n) → Vector n → Rat
  | [], v => F v
  | k :: ks, v => mix (v k) (productMean F ks (setAt v k 0)) (productMean F ks (setAt v k 1))

theorem productMean_forecast (ts : List (Term n)) (ks : List (Fin n)) (v : Vector n) :
    productMean (fun x ↦ forecast x ts) ks v = forecast v ts := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih => simp only [productMean, ih, forecast_interpolates]

def selectBool (p l r : Rat) : Bool :=
  if p = 0 then false else if p = 1 then true else decide (r < l)
def bitVal (b : Bool) : Rat := if b then 1 else 0

theorem chosen_le_mean {p l r : Rat} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (if selectBool p l r then r else l) ≤ mix p l r := by
  by_cases h₀ : p = 0
  · subst p; simp [selectBool, mix]; grind
  by_cases h₁ : p = 1
  · subst p; simp [selectBool, mix]; grind
  by_cases hs : r < l
  · have hr : r ≤ l := by grind
    simpa [selectBool,h₀,h₁,hs,mix_constant] using
      (mix_mono (p := p) hp hp' hr (Rat.le_refl (a := r)))
  · have hl : l ≤ r := by grind
    simpa [selectBool,h₀,h₁,hs,mix_constant] using
      (mix_mono (p := p) hp hp' (Rat.le_refl (a := l)) hl)

/-- Greedy execution uses two rational moment evaluations and one recursive
    branch at each bit. It never materializes the full outcome law. -/
def greedy (ts : List (Term n)) : List (Fin n) → Vector n → Vector n
  | [], v => v
  | k :: ks, v =>
    let b := selectBool (v k) (forecast (setAt v k 0) ts) (forecast (setAt v k 1) ts)
    greedy ts ks (setAt v k (bitVal b))

theorem valid_set {v : Vector n} (hv : Valid v) (k : Fin n) (b : Bool) :
    Valid (setAt v k (bitVal b)) := by
  intro i
  by_cases hik : i = k
  · cases b <;> simp [setAt,hik,bitVal] <;> decide
  · simpa [setAt,hik] using hv i

theorem greedy_le (ts : List (Term n)) (ks : List (Fin n)) (v : Vector n) (hv : Valid v) :
    forecast (greedy ts ks v) ts ≤ forecast v ts := by
  induction ks generalizing v with
  | nil => exact Rat.le_refl
  | cons k ks ih =>
    let l := forecast (setAt v k 0) ts
    let r := forecast (setAt v k 1) ts
    let b := selectBool (v k) l r
    have h := chosen_le_mean (l := l) (r := r) (hv k).1 (hv k).2
    rw [show mix (v k) l r = forecast v ts from forecast_interpolates v k ts] at h
    change (if b then r else l) ≤ forecast v ts at h
    have hk : forecast (setAt v k (bitVal b)) ts ≤ forecast v ts := by
      cases hb : b <;> simpa [hb,bitVal,l,r] using h
    exact Rat.le_trans (ih _ (valid_set hv k b)) hk

def fullRound (ts : List (Term n)) (v : Vector n) : Vector n := greedy ts (List.finRange n) v

theorem set_compatible (v : Vector n) (k : Fin n) (l r : Rat) :
    Compatible v (setAt v k (bitVal (selectBool (v k) l r))) := by
  intro i
  by_cases hik : i = k
  · subst i; constructor <;> intro h <;> simp [setAt,h,selectBool,bitVal]
  · simp [setAt,hik]

theorem compatible_trans {p v w : Vector n} (h₁ : Compatible p v) (h₂ : Compatible v w) :
    Compatible p w := fun i ↦ ⟨(h₂ i).1 ∘ (h₁ i).1, (h₂ i).2 ∘ (h₁ i).2⟩

theorem greedy_compatible (ts : List (Term n)) (ks : List (Fin n)) (v : Vector n) :
    Compatible v (greedy ts ks v) := by
  induction ks generalizing v with
  | nil => exact fun i ↦ ⟨id,id⟩
  | cons k ks ih =>
    exact compatible_trans (set_compatible v k _ _) (ih _)

theorem bit_of_mem (ts : List (Term n)) (ks : List (Fin n)) (v : Vector n) (i : Fin n)
    (hi : i ∈ ks) : IsBit (greedy ts ks v i) := by
  induction ks generalizing v with
  | nil => simp at hi
  | cons k ks ih =>
    rcases List.mem_cons.mp hi with hk | hk
    · subst i
      let b := selectBool (v k) (forecast (setAt v k 0) ts) (forecast (setAt v k 1) ts)
      let u := setAt v k (bitVal b)
      have h := greedy_compatible ts ks u k
      change IsBit (greedy ts ks u k)
      cases hb : b with
      | false => exact Or.inl (h.1 (by simp [u,setAt,hb,bitVal]))
      | true => exact Or.inr (h.2 (by simp [u,setAt,hb,bitVal]))
    · exact ih _ hk

theorem full_vertex (ts : List (Term n)) (v : Vector n) : Vertex (fullRound ts v) :=
  fun i ↦ bit_of_mem ts (List.finRange n) v i (List.mem_finRange i)

/-- Probability of the given bit assignment on the listed coordinates. -/
def assignmentWeight (p v : Vector n) : List (Fin n) → Rat
  | [] => 1
  | k :: ks => (if v k = 0 then 1-p k else p k) * assignmentWeight p v ks

theorem compatible_weight_pos (p v : Vector n) (hp : Valid p) (hv : Vertex v)
    (hcomp : Compatible p v) (ks : List (Fin n)) : 0 < assignmentWeight p v ks := by
  induction ks with
  | nil => change (0 : Rat) < 1; decide
  | cons k ks ih =>
    have h₀ := (hcomp k).1
    have h₁ := (hcomp k).2
    have h := hp k
    have hb := hv k
    have hk : 0 < (if v k = 0 then 1-p k else p k) := by
      by_cases he : v k = 0
      · simp only [he,ite_true]; grind
      · simp only [he,ite_false]; grind
    exact Rat.mul_pos hk ih

theorem full_supported (ts : List (Term n)) (p : Vector n) (hp : Valid p) :
    0 < assignmentWeight p (fullRound ts p) (List.finRange n) :=
  compatible_weight_pos p _ hp (full_vertex ts p) (greedy_compatible ts _ p) _

def Covered (ks : List (Fin n)) (v : Vector n) : Prop := ∀ i, i ∈ ks ∨ IsBit (v i)

theorem covered_set {v : Vector n} {k : Fin n} {ks : List (Fin n)}
    (hc : Covered (k :: ks) v) (b : Bool) : Covered ks (setAt v k (bitVal b)) := by
  intro i
  by_cases hik : i = k
  · right; subst i; cases b <;> simp [IsBit,setAt,bitVal]
  · rcases hc i with h | h
    · left; exact (List.mem_cons.mp h).resolve_left hik
    · right; simpa [setAt,hik] using h

theorem productMean_mono_vertex (f g : Vector n → Rat)
    (hle : ∀ w, Vertex w → f w ≤ g w) (ks : List (Fin n)) (v : Vector n)
    (hv : Valid v) (hc : Covered ks v) : productMean f ks v ≤ productMean g ks v := by
  induction ks generalizing v with
  | nil =>
    exact hle v fun i ↦ (hc i).resolve_left (by simp)
  | cons k ks ih =>
    exact mix_mono (hv k).1 (hv k).2
      (ih _ (valid_set hv k false) (covered_set hc false))
      (ih _ (valid_set hv k true) (covered_set hc true))

theorem productMean_add_const (f : Vector n → Rat) (e : Rat) (ks : List (Fin n)) (v : Vector n) :
    productMean (fun w ↦ f w + e) ks v = productMean f ks v + e := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih => simp only [productMean,ih,mix_add,mix_constant]

/-- Only one error on either side of the full conditional-expectation procedure.
    The two-sided approximation hypothesis is needed only on Boolean outcomes. -/
theorem surrogate_error_once (ts : List (Term n)) (truth : Vector n → Rat)
    (e : Rat) (h₁ : ∀ w, Vertex w → truth w ≤ forecast w ts + e)
    (h₂ : ∀ w, Vertex w → forecast w ts ≤ truth w + e) (p : Vector n) (hp : Valid p) :
    truth (fullRound ts p) ≤ productMean truth (List.finRange n) p + 2*e := by
  have a := h₁ _ (full_vertex ts p)
  have b : forecast (fullRound ts p) ts ≤ forecast p ts := greedy_le ts _ p hp
  have c := productMean_mono_vertex (fun w ↦ forecast w ts) (fun w ↦ truth w + e) h₂
    (List.finRange n) p hp (fun i ↦ Or.inl (List.mem_finRange i))
  rw [productMean_forecast, productMean_add_const] at c
  grind

/-- Each item is an input coefficient of a fixed client's post-pivot affine form. -/
abbrev Weight (n : Nat) := Fin n × Rat

def linearValue (v : Vector n) : List (Weight n) → Rat
  | [] => 0
  | (i,c) :: ts => c * v i + linearValue v ts

def linearTerms (z : Rat) : List (Weight n) → List (Term n)
  | [] => []
  | (i,c) :: ts => ⟨z*c,.one i⟩ :: linearTerms z ts

def innerPairs (z : Rat) (w : Weight n) : List (Weight n) → List (Term n)
  | [] => []
  | (j,c) :: ts => ⟨z*w.2*c,.two w.1 j⟩ :: innerPairs z w ts

def productTerms (z : Rat) (v : List (Weight n)) (w : List (Weight n)) : List (Term n) :=
  v.flatMap fun i ↦ innerPairs z i w

theorem forecast_append (v : Vector n) (xs ys : List (Term n)) :
    forecast v (xs ++ ys) = forecast v xs + forecast v ys := by
  induction xs with
  | nil => simp [forecast,Rat.zero_add]
  | cons x xs ih => simp [forecast,ih,Rat.add_assoc]

theorem linearTerms_value (v : Vector n) (z : Rat) (xs : List (Weight n)) :
    forecast v (linearTerms z xs) = z*linearValue v xs := by
  induction xs with
  | nil => simp [linearTerms,forecast,linearValue]
  | cons x xs ih =>
    rcases x with ⟨i,c⟩
    simp only [linearTerms,forecast,atomValue,ih,linearValue]
    grind

theorem atom_two_vertex {v : Vector n} (hv : Vertex v) (i j : Fin n) :
    atomValue v (.two i j) = v i * v j := by
  by_cases h : i = j
  · subst j
    rcases hv i with h | h <;> simp [atomValue,h]
  · simp [atomValue,h]

theorem innerPairs_value (v : Vector n) (hv : Vertex v) (z : Rat) (w : Weight n)
    (xs : List (Weight n)) :
    forecast v (innerPairs z w xs) = z*w.2*v w.1*linearValue v xs := by
  induction xs with
  | nil => simp [innerPairs,forecast,linearValue]
  | cons x xs ih =>
    rcases x with ⟨i,c⟩
    simp only [innerPairs,forecast,atom_two_vertex hv,ih,linearValue]
    grind

theorem productTerms_value (v : Vector n) (hv : Vertex v) (z : Rat) (ys ds : List (Weight n)) :
    forecast v (productTerms z ys ds) = z*linearValue v ys*linearValue v ds := by
  induction ys with
  | nil => simp [productTerms,forecast,linearValue]
  | cons w ys ih =>
    rcases w with ⟨i,c⟩
    simp only [productTerms,List.flatMap_cons,forecast_append,innerPairs_value v hv]
    change z*c*v i*linearValue v ds + forecast v (productTerms z ys ds) =
      z*(c*v i+linearValue v ys)*linearValue v ds
    rw [ih]
    grind

/-- Rational coefficients of one client after fixing the pivot and the virtual cutoff. -/
structure ClientRow (n : Nat) where
  intercept : Rat
  slope : Rat
  backup : Rat
  tail : Rat
  mass : List (Weight n)
  cost : List (Weight n)

def ClientRow.terms (r : ClientRow n) : List (Term n) :=
  ⟨r.backup,.constant⟩ :: (linearTerms r.intercept r.cost ++
    linearTerms (r.tail-r.backup) r.mass ++ productTerms r.slope r.mass r.cost)

def ClientRow.realized (r : ClientRow n) (v : Vector n) : Rat :=
  let y := linearValue v r.mass
  let V := linearValue v r.cost
  (r.intercept+r.slope*y)*V + (1-y)*r.backup + r.tail*y

theorem clientRow_vertex (r : ClientRow n) (v : Vector n) (hv : Vertex v) :
    forecast v r.terms = r.realized v := by
  simp only [ClientRow.terms,forecast,atomValue,forecast_append,linearTerms_value,
    productTerms_value v hv,ClientRow.realized]
  grind

/-- The pivot opening is the constant, the facility survival charges are linear,
    and different clients may share bits. -/
def stageTerms (pivotFee : Rat) (siteWeights : List (Weight n)) (rows : List (ClientRow n)) :
    List (Term n) :=
  ⟨pivotFee,.constant⟩ :: (linearTerms 1 siteWeights ++ rows.flatMap ClientRow.terms)

def rowsValue (v : Vector n) : List (ClientRow n) → Rat
  | [] => 0
  | r :: rs => r.realized v + rowsValue v rs

theorem clientRows_vertex (rows : List (ClientRow n)) (v : Vector n) (hv : Vertex v) :
    forecast v (rows.flatMap ClientRow.terms) = rowsValue v rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [forecast_append,clientRow_vertex r v hv,ih,rowsValue]

theorem stage_vertex (pivotFee : Rat) (siteWeights : List (Weight n)) (rows : List (ClientRow n))
    (v : Vector n) (hv : Vertex v) :
    forecast v (stageTerms pivotFee siteWeights rows) =
      pivotFee + linearValue v siteWeights + rowsValue v rows := by
  simp only [stageTerms,forecast,atomValue,forecast_append,linearTerms_value,clientRows_vertex rows v hv]
  grind

theorem innerPairs_length (z : Rat) (w : Weight n) (xs : List (Weight n)) :
    (innerPairs z w xs).length = xs.length := by
  induction xs with | nil => rfl | cons x xs ih => cases x; simp [innerPairs,ih]

theorem productTerms_length (z : Rat) (ys ds : List (Weight n)) :
    (productTerms z ys ds).length = ys.length*ds.length := by
  induction ys with
  | nil => simp [productTerms]
  | cons x xs ih =>
    simp only [productTerms,List.flatMap_cons,List.length_append,innerPairs_length,List.length_cons]
    change ds.length+(productTerms z xs ds).length = (xs.length+1)*ds.length
    rw [ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem linearTerms_length (z : Rat) (xs : List (Weight n)) :
    (linearTerms z xs).length = xs.length := by
  induction xs with | nil => rfl | cons x xs ih => cases x; simp [linearTerms,ih]

theorem clientRow_length (r : ClientRow n) :
    r.terms.length = r.cost.length+r.mass.length+r.mass.length*r.cost.length+1 := by
  simp [ClientRow.terms,linearTerms_length,productTerms_length,Nat.add_assoc]

/-- A positively weighted pivot or no-op together with its conditional target law. -/
structure Source (n : Nat) where
  weight : Rat
  survival : Vector n
  terms : List (Term n)

def Source.score (s : Source n) := forecast s.survival s.terms

def bestSource (a : Source n) : List (Source n) → Source n
  | [] => a
  | b :: bs => bestSource (if b.score < a.score then b else a) bs

theorem bestSource_mem (a : Source n) (xs : List (Source n)) :
    bestSource a xs ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp [bestSource]
  | cons b bs ih =>
    by_cases h : b.score < a.score
    · simp only [bestSource,h,ite_true]
      rcases List.mem_cons.mp (ih b) with he | he
      · simp [he]
      · simp [he]
    · simp only [bestSource,h,ite_false]
      rcases List.mem_cons.mp (ih a) with he | he
      · simp [he]
      · simp [he]

theorem bestSource_le (a : Source n) (xs : List (Source n)) :
    ∀ s ∈ a :: xs, (bestSource a xs).score ≤ s.score := by
  induction xs generalizing a with
  | nil =>
    intro s hs
    have h : s = a := by simpa using hs
    subst s; exact Rat.le_refl
  | cons b bs ih =>
    intro s hs
    by_cases h : b.score < a.score
    · simp only [bestSource,h,ite_true]
      rcases List.mem_cons.mp hs with he | he
      · subst s
        exact Rat.le_trans (ih b b (by simp)) (by grind)
      · exact ih b s he
    · simp only [bestSource,h,ite_false]
      rcases List.mem_cons.mp hs with he | he
      · subst s; exact ih a a (by simp)
      · rcases List.mem_cons.mp he with he | he
        · subst s; exact Rat.le_trans (ih a a (by simp)) (by grind)
        · exact ih a s (by simp [he])

def sourceSum (f : Source n → Rat) : List (Source n) → Rat
  | [] => 0
  | a :: xs => a.weight*f a + sourceSum f xs

theorem sourceSum_mono (xs : List (Source n)) (f g : Source n → Rat)
    (hw : ∀ s ∈ xs, 0 ≤ s.weight) (hfg : ∀ s ∈ xs, f s ≤ g s) :
    sourceSum f xs ≤ sourceSum g xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    have ha := hfg a (by simp)
    have hd : 0 ≤ g a-f a := by grind
    have hpos := Rat.mul_nonneg (hw a (by simp)) hd
    have ht := ih (fun s hs ↦ hw s (by simp [hs])) (fun s hs ↦ hfg s (by simp [hs]))
    simp only [sourceSum]
    grind

theorem sourceSum_add_const (xs : List (Source n)) (f : Source n → Rat) (e : Rat) :
    sourceSum (fun s ↦ f s+e) xs = sourceSum f xs + e * sourceSum (fun _ ↦ 1) xs := by
  induction xs with
  | nil => simp [sourceSum,Rat.zero_add]
  | cons a xs ih => simp only [sourceSum,ih]; grind

theorem sourceSum_const (xs : List (Source n)) (e : Rat) :
    sourceSum (fun _ ↦ e) xs = e * sourceSum (fun _ ↦ 1) xs := by
  induction xs with
  | nil => simp [sourceSum]
  | cons a xs ih => simp only [sourceSum,ih]; grind

/-- A full stage, including pivot selection. Its executed path contains no
    evaluation of the reference product law. -/
def resolveStage (a : Source n) (xs : List (Source n)) : Source n × Vector n :=
  let s := bestSource a xs
  (s,fullRound s.terms s.survival)

theorem full_stage_error (a : Source n) (xs : List (Source n))
    (truth : Source n → Vector n → Rat) (e : Rat)
    (hp : ∀ s ∈ a :: xs, Valid s.survival) (hw : ∀ s ∈ a :: xs, 0 < s.weight)
    (hunit : sourceSum (fun _ ↦ 1) (a :: xs) = 1)
    (h₁ : ∀ s ∈ a :: xs, ∀ w, Vertex w → truth s w ≤ forecast w s.terms + e)
    (h₂ : ∀ s ∈ a :: xs, ∀ w, Vertex w → forecast w s.terms ≤ truth s w + e) :
    truth (resolveStage a xs).1 (resolveStage a xs).2 ≤
      sourceSum (fun s ↦ productMean (truth s) (List.finRange n) s.survival) (a :: xs) + 2*e := by
  let s := bestSource a xs
  let V := fullRound s.terms s.survival
  have hs : s ∈ a :: xs := bestSource_mem a xs
  have hnon : ∀ t ∈ a :: xs, 0 ≤ t.weight := by
    intro t ht
    have hh := hw t ht
    grind
  have hl := h₁ s hs V (full_vertex _ _)
  have hred : forecast V s.terms ≤ s.score := greedy_le s.terms _ _ (hp s hs)
  have hmin := sourceSum_mono (a :: xs) (fun _ ↦ s.score) Source.score hnon (bestSource_le a xs)
  rw [sourceSum_const,hunit,Rat.mul_one] at hmin
  let means : Source n → Rat := fun t ↦ productMean (truth t) (List.finRange n) t.survival
  have h₃ : ∀ t ∈ a :: xs, t.score ≤ means t + e := by
    intro t ht
    have h := productMean_mono_vertex (fun v ↦ forecast v t.terms) (fun v ↦ truth t v + e)
      (h₂ t ht) (List.finRange n) t.survival (hp t ht) (fun i ↦ Or.inl (List.mem_finRange i))
    rwa [productMean_forecast,productMean_add_const] at h
  have hmean := sourceSum_mono (a :: xs) Source.score (fun t ↦ means t+e) hnon h₃
  rw [sourceSum_add_const,hunit,Rat.mul_one] at hmean
  change truth s V ≤ sourceSum means (a :: xs) + 2*e
  grind

namespace Examples

private def half : Vector 2 := fun _ ↦ 1/2
private def t : List (Term 2) :=
  [⟨-3,.two 0 0⟩, ⟨5,.two 0 1⟩, ⟨-1,.one 1⟩]

-- Shared indices use their first moment. The minimizing first bit changes the
-- preferred second bit, which makes this a genuinely conditional example.
#guard forecast half t = -3/4
#guard fullRound t half 0 = 1 ∧ fullRound t half 1 = 0
#guard forecast (fullRound t half) t = -3

-- The unconstrained polynomial prefers (1,0); both coordinates below are forced.
private def forced : Vector 2 := fun i ↦ if i = 0 then 0 else 1
#guard fullRound t forced 0 = 0 ∧ fullRound t forced 1 = 1

private def smallRow : ClientRow 2 :=
  ⟨2,-1,5,3,[(0,1/2),(1,1/2)],[(0,2),(1,4)]⟩
private def pivot : Source 2 := ⟨1/3,half,stageTerms 0 [] [smallRow]⟩
private def idle : Source 2 := ⟨2/3,half,t⟩
#guard (resolveStage pivot [idle]).1.score = -3/4
#guard (resolveStage pivot [idle]).2 0 = 1

end Examples

end UFL.DeRand
