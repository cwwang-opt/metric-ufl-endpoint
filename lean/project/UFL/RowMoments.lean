import UFL.DeRand

/-! A linear-size client-row evaluator for the quadratic conditional expectation.
    The direct expansion in `DeRand` serves as its independently specified oracle. -/

namespace UFL.DeRand

structure SiteCoeff (n : Nat) where
  site : Fin n
  mass : Rat
  cost : Rat

def SiteCoeff.asMass (a : SiteCoeff n) : Weight n := (a.site,a.mass)
def SiteCoeff.asCost (a : SiteCoeff n) : Weight n := (a.site,a.cost)

private def matchDiag (v : Vector n) (i : Fin n) : List (SiteCoeff n) → Rat
  | [] => 0
  | a :: xs => (if i = a.site then a.cost * v i * (1-v i) else 0) + matchDiag v i xs

private theorem inner_general (v : Vector n) (z : Rat) (a : SiteCoeff n)
    (xs : List (SiteCoeff n)) :
    forecast v (innerPairs z a.asMass (xs.map SiteCoeff.asCost)) =
      z*a.mass*(v a.site*linearValue v (xs.map SiteCoeff.asCost) + matchDiag v a.site xs) := by
  induction xs with
  | nil => simp [innerPairs,forecast,linearValue,matchDiag,Rat.add_zero]
  | cons b xs ih =>
    by_cases he : a.site = b.site
    · simp only [List.map_cons,SiteCoeff.asMass,SiteCoeff.asCost,innerPairs,forecast,
        atomValue,he,ite_true,linearValue,matchDiag] at ih ⊢
      grind
    · simp only [List.map_cons,SiteCoeff.asMass,SiteCoeff.asCost,innerPairs,forecast,
        atomValue,he,ite_false,linearValue,matchDiag] at ih ⊢
      grind

private theorem match_none (v : Vector n) (i : Fin n) (xs : List (SiteCoeff n))
    (h : i ∉ xs.map SiteCoeff.site) : matchDiag v i xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp [matchDiag,h.1,ih h.2,Rat.zero_add]

private theorem match_one (v : Vector n) (a : SiteCoeff n) (xs : List (SiteCoeff n))
    (hn : (xs.map SiteCoeff.site).Nodup) (ha : a ∈ xs) :
    matchDiag v a.site xs = a.cost*v a.site*(1-v a.site) := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    have h := List.nodup_cons.mp hn
    rcases List.mem_cons.mp ha with he | he
    · subst b; simp [matchDiag,match_none v a.site xs h.1,Rat.add_zero]
    · have hne : a.site ≠ b.site := by
        intro eqn
        exact h.1 (List.mem_map.mpr ⟨a,he,eqn⟩)
      simp [matchDiag,hne,ih h.2 he,Rat.zero_add]

def diagonal (v : Vector n) : List (SiteCoeff n) → Rat
  | [] => 0
  | a :: xs => a.mass*a.cost*v a.site*(1-v a.site) + diagonal v xs

private theorem partial_cross (v : Vector n) (z : Rat) (xs ds : List (SiteCoeff n))
    (hn : (ds.map SiteCoeff.site).Nodup) (hsub : ∀ a ∈ xs, a ∈ ds) :
    forecast v (productTerms z (xs.map SiteCoeff.asMass) (ds.map SiteCoeff.asCost)) =
      z*(linearValue v (xs.map SiteCoeff.asMass)*linearValue v (ds.map SiteCoeff.asCost) +
        diagonal v xs) := by
  induction xs with
  | nil => simp [productTerms,forecast,linearValue,diagonal,Rat.add_zero]
  | cons a xs ih =>
    have hi := ih (fun b hb ↦ hsub b (List.mem_cons_of_mem _ hb))
    have hmatch := match_one v a ds hn (hsub a (by simp))
    have hinner := inner_general v z a ds
    rw [hmatch] at hinner
    simp only [SiteCoeff.asMass] at hinner
    simp only [List.map_cons,productTerms,List.flatMap_cons,forecast_append,
      SiteCoeff.asMass,linearValue,diagonal] at hi ⊢
    grind

/-- Exact mixed second moment. Each marginal and the diagonal correction
    are a single pass; the identity holds after any subset of bits is fixed. -/
theorem mixed_moment (v : Vector n) (z : Rat) (xs : List (SiteCoeff n))
    (hn : (xs.map SiteCoeff.site).Nodup) :
    forecast v (productTerms z (xs.map SiteCoeff.asMass) (xs.map SiteCoeff.asCost)) =
      z*(linearValue v (xs.map SiteCoeff.asMass)*linearValue v (xs.map SiteCoeff.asCost) +
        diagonal v xs) := partial_cross v z xs xs hn (fun _ h ↦ h)

structure AlignedRow (n : Nat) where
  intercept : Rat
  slope : Rat
  backup : Rat
  tail : Rat
  sites : List (SiteCoeff n)

def AlignedRow.expanded (a : AlignedRow n) : ClientRow n :=
  ⟨a.intercept,a.slope,a.backup,a.tail,a.sites.map SiteCoeff.asMass,a.sites.map SiteCoeff.asCost⟩

def AlignedRow.score (a : AlignedRow n) (v : Vector n) : Rat :=
  let y := linearValue v (a.sites.map SiteCoeff.asMass)
  let V := linearValue v (a.sites.map SiteCoeff.asCost)
  a.backup + a.intercept*V + (a.tail-a.backup)*y + a.slope*(y*V+diagonal v a.sites)

theorem fast_row_exact (a : AlignedRow n) (v : Vector n)
    (hn : (a.sites.map SiteCoeff.site).Nodup) :
    a.score v = forecast v a.expanded.terms := by
  simp only [AlignedRow.score,AlignedRow.expanded,ClientRow.terms,forecast,atomValue,
    forecast_append,linearTerms_value,mixed_moment v _ _ hn]
  grind

def fastRows (v : Vector n) : List (AlignedRow n) → Rat
  | [] => 0
  | r :: rs => r.score v + fastRows v rs

private theorem fast_rows_exact (v : Vector n) (rs : List (AlignedRow n))
    (hn : ∀ r ∈ rs, (r.sites.map SiteCoeff.site).Nodup) :
    fastRows v rs = forecast v ((rs.map AlignedRow.expanded).flatMap ClientRow.terms) := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    have h := ih (fun r hr ↦ hn r (List.mem_cons_of_mem _ hr))
    simp only [fastRows,List.map_cons,List.flatMap_cons,forecast_append,
      fast_row_exact a v (hn a (by simp)),h]

def fastStage (fee : Rat) (fees : List (Weight n)) (rows : List (AlignedRow n))
    (v : Vector n) : Rat := fee + linearValue v fees + fastRows v rows

theorem fast_stage_exact (fee : Rat) (fees : List (Weight n)) (rows : List (AlignedRow n))
    (hn : ∀ r ∈ rows, (r.sites.map SiteCoeff.site).Nodup) (v : Vector n) :
    fastStage fee fees rows v = forecast v (stageTerms fee fees (rows.map AlignedRow.expanded)) := by
  simp only [fastStage,stageTerms,forecast,atomValue,forecast_append,linearTerms_value,
    fast_rows_exact v rows hn]
  grind

def greedyBy (G : Vector n → Rat) : List (Fin n) → Vector n → Vector n
  | [], v => v
  | k :: ks, v =>
    let b := selectBool (v k) (G (setAt v k 0)) (G (setAt v k 1))
    greedyBy G ks (setAt v k (bitVal b))

/-- Substitution of a certified fast oracle preserves every bit chosen. -/
theorem greedyBy_eq (ts : List (Term n)) (G : Vector n → Rat) (h : ∀ v, G v = forecast v ts)
    (ks : List (Fin n)) (p : Vector n) : greedyBy G ks p = greedy ts ks p := by
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih => simp only [greedyBy,greedy,h,ih]

/-- Pivot or idle input whose client rows have one entry per physical bit. -/
structure InputSource (n : Nat) where
  weight : Rat
  survival : Vector n
  fee : Rat
  siteFees : List (Weight n)
  rows : List (AlignedRow n)
  distinct : ∀ r ∈ rows, (r.sites.map SiteCoeff.site).Nodup

def InputSource.expanded (s : InputSource n) : Source n :=
  ⟨s.weight,s.survival,stageTerms s.fee s.siteFees (s.rows.map AlignedRow.expanded)⟩

def InputSource.value (s : InputSource n) (v : Vector n) : Rat :=
  fastStage s.fee s.siteFees s.rows v

theorem fast_input_value (s : InputSource n) (v : Vector n) :
    s.value v = forecast v s.expanded.terms := fast_stage_exact _ _ _ s.distinct v

def bestInput (a : InputSource n) : List (InputSource n) → InputSource n
  | [] => a
  | b :: bs => bestInput (if b.value b.survival < a.value a.survival then b else a) bs

theorem best_input_correct (a : InputSource n) (xs : List (InputSource n)) :
    (bestInput a xs).expanded = bestSource a.expanded (xs.map InputSource.expanded) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have ha : a.value a.survival = a.expanded.score := fast_input_value a _
    have hb : b.value b.survival = b.expanded.score := fast_input_value b _
    by_cases ht : b.expanded.score < a.expanded.score <;>
      simp only [bestInput,List.map_cons,bestSource,ha,hb,ht,ite_true,ite_false,ih]

/-- Executable implementation, including pivot selection. It evaluates each
    client from two first moments and one diagonal correction. -/
def resolveFast (a : InputSource n) (xs : List (InputSource n)) : InputSource n × Vector n :=
  let s := bestInput a xs
  (s,greedyBy s.value (List.finRange n) s.survival)

theorem resolve_fast_correct (a : InputSource n) (xs : List (InputSource n)) :
    ((resolveFast a xs).1.expanded,(resolveFast a xs).2) =
      resolveStage a.expanded (xs.map InputSource.expanded) := by
  let s := bestInput a xs
  change (s.expanded,greedyBy s.value (List.finRange n) s.survival) = _
  rw [greedyBy_eq s.expanded.terms s.value (fast_input_value s)]
  unfold resolveStage fullRound
  rw [←best_input_correct]
  rfl

private def countedGreedy (G : Vector n → Rat) : List (Fin n) → Vector n → Vector n × Nat
  | [], v => (v,0)
  | k :: ks, v =>
    let left := G (setAt v k 0)
    let right := G (setAt v k 1)
    let b := selectBool (v k) left right
    let rest := countedGreedy G ks (setAt v k (bitVal b))
    (rest.1,2+rest.2)

theorem greedy_score_calls (G : Vector n → Rat) (ks : List (Fin n)) (p : Vector n) :
    countedGreedy G ks p = (greedyBy G ks p, 2*ks.length) := by
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih => simp [countedGreedy,greedyBy,ih,Nat.mul_add,Nat.add_comm]

end UFL.DeRand
