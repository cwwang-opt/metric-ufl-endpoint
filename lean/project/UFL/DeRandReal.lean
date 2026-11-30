import UFL.RowMoments
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The executable controller uses rational arithmetic; the objective against
    which its output is certified can take arbitrary real values. -/

namespace UFL.DeRand

noncomputable def realProduct (F : Vector n → ℝ) : List (Fin n) → Vector n → ℝ
  | [], v => F v
  | k :: ks, v =>
    (1-(v k : ℝ))*realProduct F ks (setAt v k 0) + (v k : ℝ)*realProduct F ks (setAt v k 1)

private theorem real_product_upper (f : Vector n → Rat) (g : Vector n → ℝ) (e : ℝ)
    (h : ∀ w, Vertex w → (f w : ℝ) ≤ g w + e) (ks : List (Fin n))
    (p : Vector n) (hp : Valid p) (hc : Covered ks p) :
    (productMean f ks p : ℝ) ≤ realProduct g ks p + e := by
  induction ks generalizing p with
  | nil => exact h p fun i ↦ (hc i).resolve_left (by simp)
  | cons k ks ih =>
    have h₀ := ih _ (valid_set hp k false) (covered_set hc false)
    have h₁ := ih _ (valid_set hp k true) (covered_set hc true)
    change (productMean f ks (setAt p k 0) : ℝ) ≤ realProduct g ks (setAt p k 0) + e at h₀
    change (productMean f ks (setAt p k 1) : ℝ) ≤ realProduct g ks (setAt p k 1) + e at h₁
    have ha : (0 : ℝ) ≤ (p k : ℝ) := by exact_mod_cast (hp k).1
    have hb : (p k : ℝ) ≤ 1 := by exact_mod_cast (hp k).2
    have u := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hb)
    have w := mul_le_mul_of_nonneg_left h₁ ha
    simp only [productMean,mix,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,realProduct]
    linarith only [u,w]

noncomputable def realSourceSum (g : Source n → ℝ) : List (Source n) → ℝ
  | [] => 0
  | s :: ss => (s.weight : ℝ)*g s + realSourceSum g ss

private theorem real_source_upper (xs : List (Source n)) (f : Source n → Rat)
    (g : Source n → ℝ) (e : ℝ) (hw : ∀ s ∈ xs, 0 ≤ s.weight)
    (h : ∀ s ∈ xs, (f s : ℝ) ≤ g s+e) :
    (sourceSum f xs : ℝ) ≤ realSourceSum g xs + e*(sourceSum (fun _ ↦ 1) xs : ℝ) := by
  induction xs with
  | nil => simp [sourceSum,realSourceSum]
  | cons a xs ih =>
    have hi := ih (fun s hs ↦ hw s (List.mem_cons_of_mem _ hs))
      (fun s hs ↦ h s (List.mem_cons_of_mem _ hs))
    have hp : (0 : ℝ) ≤ (a.weight : ℝ) := by exact_mod_cast hw a (by simp)
    have hc := mul_le_mul_of_nonneg_left (h a (by simp)) hp
    simp only [sourceSum,realSourceSum,Rat.cast_add,Rat.cast_mul,mul_one]
    linarith only [hi,hc]

/-- The algorithm chooses from the support and pays the two-sided real proxy
    error once for the entire pivot-and-bit stage, regardless of bit count. -/
theorem full_stage_real (a : Source n) (xs : List (Source n))
    (truth : Source n → Vector n → ℝ) (e : ℝ)
    (hp : ∀ s ∈ a :: xs, Valid s.survival) (hw : ∀ s ∈ a :: xs, 0 < s.weight)
    (hunit : sourceSum (fun _ ↦ 1) (a :: xs) = 1)
    (h₁ : ∀ s ∈ a :: xs, ∀ w, Vertex w → truth s w ≤ (forecast w s.terms : ℝ) + e)
    (h₂ : ∀ s ∈ a :: xs, ∀ w, Vertex w → (forecast w s.terms : ℝ) ≤ truth s w + e) :
    truth (resolveStage a xs).1 (resolveStage a xs).2 ≤
      realSourceSum (fun s ↦ realProduct (truth s) (List.finRange n) s.survival) (a :: xs) + 2*e := by
  let s := bestSource a xs
  let V := fullRound s.terms s.survival
  have hs : s ∈ a :: xs := bestSource_mem a xs
  have hnon : ∀ t ∈ a :: xs, 0 ≤ t.weight := fun t ht ↦ le_of_lt (hw t ht)
  have hl := h₁ s hs V (full_vertex _ _)
  have hred : forecast V s.terms ≤ s.score := greedy_le s.terms _ _ (hp s hs)
  have hmin := sourceSum_mono (a :: xs) (fun _ ↦ s.score) Source.score hnon (bestSource_le a xs)
  rw [sourceSum_const,hunit,Rat.mul_one] at hmin
  have hred' : (forecast V s.terms : ℝ) ≤ (s.score : ℝ) := by exact_mod_cast hred
  have hmin' : (s.score : ℝ) ≤ (sourceSum Source.score (a :: xs) : ℝ) := by exact_mod_cast hmin
  let means : Source n → ℝ := fun t ↦ realProduct (truth t) (List.finRange n) t.survival
  have hm : ∀ t ∈ a :: xs, (t.score : ℝ) ≤ means t + e := by
    intro t ht
    have h := real_product_upper (fun w ↦ forecast w t.terms) (truth t) e (h₂ t ht)
      (List.finRange n) t.survival (hp t ht) (fun i ↦ Or.inl (List.mem_finRange i))
    rwa [productMean_forecast] at h
  have hmean := real_source_upper (a :: xs) Source.score means e hnon hm
  rw [hunit,Rat.cast_one,mul_one] at hmean
  change truth s V ≤ realSourceSum means (a :: xs) + 2*e
  linarith only [hl,hred',hmin',hmean]

/-- The same real objective guarantee applies directly to the executable
    first/second-moment implementation, including its pivot choice. -/
theorem fast_stage_real (a : InputSource n) (xs : List (InputSource n))
    (truth : Source n → Vector n → ℝ) (e : ℝ)
    (hp : ∀ s ∈ a.expanded :: xs.map InputSource.expanded, Valid s.survival)
    (hw : ∀ s ∈ a.expanded :: xs.map InputSource.expanded, 0 < s.weight)
    (hunit : sourceSum (fun _ ↦ 1) (a.expanded :: xs.map InputSource.expanded) = 1)
    (h₁ : ∀ s ∈ a.expanded :: xs.map InputSource.expanded, ∀ w, Vertex w →
      truth s w ≤ (forecast w s.terms : ℝ) + e)
    (h₂ : ∀ s ∈ a.expanded :: xs.map InputSource.expanded, ∀ w, Vertex w →
      (forecast w s.terms : ℝ) ≤ truth s w + e) :
    truth (resolveFast a xs).1.expanded (resolveFast a xs).2 ≤
      realSourceSum (fun s ↦ realProduct (truth s) (List.finRange n) s.survival)
        (a.expanded :: xs.map InputSource.expanded) + 2*e := by
  have he := resolve_fast_correct a xs
  have he' := congrArg (fun z : Source n × Vector n ↦ truth z.1 z.2) he
  change truth (resolveFast a xs).1.expanded (resolveFast a xs).2 =
    truth (resolveStage a.expanded (xs.map InputSource.expanded)).1
      (resolveStage a.expanded (xs.map InputSource.expanded)).2 at he'
  rw [he']
  exact full_stage_real _ _ truth e hp hw hunit h₁ h₂

/-- Uniform clock coefficient errors propagate through the physical client row.
    `backup` and the discounted tail are shared by the true and proxy costs. -/
theorem coefficient_error (K B Kh Bh y V backup tail κ : ℝ)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hV : 0 ≤ V)
    (hK : |K-Kh| ≤ κ) (hB : |B-Bh| ≤ κ) :
    |((K+B*y)*V+(1-y)*backup+tail*y)-((Kh+Bh*y)*V+(1-y)*backup+tail*y)| ≤ 2*κ*V := by
  rw [show ((K+B*y)*V+(1-y)*backup+tail*y)-((Kh+Bh*y)*V+(1-y)*backup+tail*y) =
    ((K-Kh)+(B-Bh)*y)*V by ring,abs_mul,abs_of_nonneg hV]
  apply mul_le_mul_of_nonneg_right _ hV
  calc
    |K-Kh+(B-Bh)*y| ≤ |K-Kh|+|(B-Bh)*y| := abs_add_le _ _
    _ = |K-Kh| + |B-Bh| * y := by rw [abs_mul,abs_of_nonneg hy]
    _ ≤ κ+κ := add_le_add hK ((mul_le_mul_of_nonneg_left hy' (abs_nonneg _)).trans (by simpa using hB))
    _ = 2*κ := by ring

end UFL.DeRand
