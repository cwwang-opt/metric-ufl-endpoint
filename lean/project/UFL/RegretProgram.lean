import UFL.ExecSelect

namespace UFL.Regret
open Finset

@[macro_inline] def cache {k : ℕ} {V : Type*} (f : Fin k → V) : Fin k → V :=
  let a := Array.ofFn f
  fun i => a[i.val]'(by simpa [a] using i.isLt)

@[simp] theorem cache_apply {k : ℕ} {V : Type*} (f : Fin k → V) (i : Fin k) :
    cache f i = f i := by simp [cache]

structure Data (m n : ℕ) where
  fee : Fin m → ℚ
  dist : Fin n → Fin m → ℚ
  B : ℚ
  base : Fin n → Fin m
  base_ok : ∀ j, fee (base j) + dist j (base j) ≤ B

variable {m n : ℕ}

def arcs (D : Data m n) (j : Fin n) : Finset (Fin m) :=
  univ.filter (fun i => D.fee i + D.dist j i ≤ D.B)

theorem arcs_nonempty (D : Data m n) (j : Fin n) : (arcs D j).Nonempty :=
  ⟨D.base j, by simp [arcs, D.base_ok]⟩

structure Counts (m n : ℕ) where
  weight : Fin n → Fin m → ℕ
  assigned : Fin n → Fin m → ℕ
  opened : Fin m → ℕ

structure Move (m n : ℕ) where
  dest : Fin n → Fin m
  y : Fin m → ℕ

def bit (a : Fin n → Fin m) (j : Fin n) (i : Fin m) : ℕ := if a j = i then 1 else 0

theorem bit_le (a : Fin n → Fin m) (j : Fin n) (i : Fin m) : bit a j i ≤ 1 := by
  simp [bit]; split <;> omega

def price (D : Data m n) (μ : ℕ) (s : Counts m n) (j : Fin n) (i : Fin m) : ℚ :=
  μ*D.dist j i + D.B*s.weight j i

def sitePrice (D : Data m n) (μ : ℕ) (s : Counts m n) (i : Fin m) : ℚ :=
  μ*D.fee i - D.B*(∑ j, (s.weight j i : ℚ))

def move (D : Data m n) (μ : ℕ) (s : Counts m n) : Move m n where
  dest := cache (fun j => UFL.ExecSelect.argmin (price D μ s j) Fin.val Fin.val_injective
    (arcs D j) (arcs_nonempty D j))
  y := cache (fun i => if D.fee i ≤ D.B ∧ sitePrice D μ s i ≤ 0 then 1 else 0)

theorem dest_spec (D : Data m n) (μ : ℕ) (s : Counts m n) (j : Fin n) :
    (move D μ s).dest j ∈ arcs D j ∧ ∀ i ∈ arcs D j,
      price D μ s j ((move D μ s).dest j) ≤ price D μ s j i := by
  simpa [move] using UFL.ExecSelect.argmin_spec (price D μ s j) Fin.val Fin.val_injective
    (arcs D j) (arcs_nonempty D j)

theorem y_le (D : Data m n) (μ : ℕ) (s : Counts m n) (i : Fin m) : (move D μ s).y i ≤ 1 := by
  simp only [move,cache_apply]; split <;> omega

def zero : Counts m n := ⟨fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩

def update (s : Counts m n) (a : Move m n) : Counts m n where
  weight := cache (fun j => cache (fun i => s.weight j i + bit a.dest j i - a.y i))
  assigned := cache (fun j => cache (fun i => s.assigned j i + bit a.dest j i))
  opened := cache (fun i => s.opened i + a.y i)

def run (D : Data m n) (μ : ℕ) : ℕ → Counts m n
  | 0 => zero
  | t+1 => let s := run D μ t; update s (move D μ s)

/-- A binary-natural countdown with one live table state. -/
def loop (D : Data m n) (μ : ℕ) : ℕ → Counts m n → Counts m n
  | 0,s => s
  | k+1,s => loop D μ k (update s (move D μ s))

theorem loop_succ (D : Data m n) (μ k : ℕ) (s : Counts m n) :
    loop D μ (k+1) s = update (loop D μ k s) (move D μ (loop D μ k s)) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (update s (move D μ s))

def runTR (D : Data m n) (μ t : ℕ) : Counts m n := loop D μ t zero

@[csimp] theorem run_eq_runTR : @run = @runTR := by
  funext m n D μ t
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih]; exact (loop_succ D μ t zero).symm

def repaired (s : Counts m n) (i : Fin m) : ℕ :=
  max (s.opened i) (univ.sup (fun j => s.assigned j i))

theorem count_inv (D : Data m n) (μ t : ℕ) :
    let s := run D μ t
    (∀ j i, s.weight j i ≤ t ∧ s.assigned j i ≤ t ∧ s.assigned j i ≤ s.opened i+s.weight j i)
    ∧ (∀ i, s.opened i ≤ t) ∧ (∀ j, ∑ i, s.assigned j i = t) := by
  induction t with
  | zero => simp [run,zero]
  | succ t ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    let s := run D μ t
    let a := move D μ s
    change (∀ j i, (update s a).weight j i ≤ t+1 ∧ (update s a).assigned j i ≤ t+1 ∧
      (update s a).assigned j i ≤ (update s a).opened i + (update s a).weight j i) ∧
      (∀ i, (update s a).opened i ≤ t+1) ∧ (∀ j, ∑ i, (update s a).assigned j i = t+1)
    simp only [update,cache_apply]
    change (∀ j i, s.weight j i ≤ t ∧ s.assigned j i ≤ t ∧ s.assigned j i ≤ s.opened i+s.weight j i) at h1
    change (∀ i, s.opened i ≤ t) at h2
    change (∀ j, ∑ i, s.assigned j i = t) at h3
    refine ⟨?_,?_,?_⟩
    · intro j i
      obtain ⟨hw,hx,hxy⟩ := h1 j i
      have := bit_le a.dest j i
      omega
    · intro i
      have hy : a.y i ≤ 1 := y_le D μ s i
      have := h2 i
      omega
    · intro j
      simp [sum_add_distrib, h3, bit]

theorem repaired_bounds (D : Data m n) (μ t : ℕ) (i : Fin m) :
    repaired (run D μ t) i ≤ t ∧ ∀ j, (run D μ t).assigned j i ≤ repaired (run D μ t) i := by
  obtain ⟨h1,h2,_⟩ := count_inv D μ t
  refine ⟨max_le (h2 i) (Finset.sup_le (fun j _ => (h1 j i).2.1)),fun j => ?_⟩
  exact (le_sup (s := univ) (f := fun k => (run D μ t).assigned k i) (mem_univ j)).trans (le_max_right _ _)

theorem expensive_zero (D : Data m n) (hd : ∀ j i, 0 ≤ D.dist j i)
    (μ t : ℕ) (i : Fin m) (hi : D.B < D.fee i) :
    (run D μ t).opened i = 0 ∧ ∀ j, (run D μ t).assigned j i = 0 := by
  induction t with
  | zero => simp [run,zero]
  | succ t ih =>
    obtain ⟨ho,hx⟩ := ih
    simp only [run,update,cache_apply,ho,hx,zero_add]
    refine ⟨by simp [move,not_le.mpr hi],fun j => ?_⟩
    have h := (dest_spec D μ (run D μ t) j).1
    simp only [arcs,mem_filter,mem_univ,true_and] at h
    have hn : (move D μ (run D μ t)).dest j ≠ i := by
      intro he; rw [he] at h; linarith [hd j i]
    simp [bit,hn]

end UFL.Regret
