import UFL.ExecPrepare

/-! Materialize all nearest-copy rows and radii before starting the scale scan. -/

namespace UFL.ExecPrepCache

variable {m n D : ℕ} {u : ℚ} {y : Fin m → ℚ} {x d : Fin n → Fin m → ℚ}

structure Stored (m n D : ℕ) where
  rows : Vector (Finset (Fin m × Fin D)) n
  radii : Vector ℚ n

@[noinline] def freeze (P : Prepare.Data D u y x d) : Stored m n D :=
  ⟨Vector.ofFn P.S,Vector.ofFn P.R⟩

@[noinline] def view (P : Prepare.Data D u y x d) (s : Stored m n D)
    (hs : s.rows.get=P.S) (hr : s.radii.get=P.R) : Prepare.Data D u y x d where
  A := P.A
  S := s.rows.get
  R := s.radii.get
  count := P.count
  subset := by rw [hs]; exact P.subset
  sizes := by rw [hs]; exact P.sizes
  near := by rw [hs,hr]; exact P.near
  radius_nonneg := by rw [hr]; exact P.radius_nonneg
  radius_sum := by rw [hs,hr]; exact P.radius_sum
  opening := P.opening
  connection := by rw [hs]; exact P.connection

def cached (P : Prepare.Data D u y x d) : Prepare.Data D u y x d :=
  view P (freeze P) (by funext j; simp [freeze,Vector.get_eq_getElem])
    (by funext j; simp [freeze,Vector.get_eq_getElem])

end UFL.ExecPrepCache
