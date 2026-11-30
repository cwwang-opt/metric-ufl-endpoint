import UFL.Controller

namespace UFL.Controller.Data
open Finset UFL.DeRand
variable {N J : ℕ} (p : Data N J)

def kept (z : Option (Fin N)) (v : UFL.DeRand.Vector N) (j : Fin J) : Finset (Fin N) :=
  univ.filter (fun i => p.keep z j i = true ∧ v i = 1)

def rowValue (z : Option (Fin N)) (v : UFL.DeRand.Vector N) (j : Fin J) : ℚ :=
  let y := ∑ _i ∈ p.kept z v j, p.g
  let V := ∑ i ∈ p.kept z v j, p.g*p.d j i
  (p.intercept+p.slope*y)*V+(1-y)*p.newCap z j+p.tail j*y

theorem list_linear (xs : List (Fin N)) (w v : Fin N → ℚ) :
    linearValue v (xs.map (fun i => (i,w i))) = (xs.map (fun i => w i*v i)).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [linearValue,ih]

theorem eligible_linear (z : Option (Fin N)) (v w : Fin N → ℚ) (hv : Vertex v) (j : Fin J) :
    linearValue v ((p.eligible z j).map (fun i => (i,w i))) = ∑ i ∈ p.kept z v j, w i := by
  have nd : (p.eligible z j).Nodup := (List.nodup_finRange N).filter (p.keep z j)
  rw [list_linear,← List.sum_toFinset _ nd]
  have he : (p.eligible z j).toFinset = univ.filter (fun i => p.keep z j i = true) := by
    ext i; simp [eligible]
  rw [he,kept,sum_filter,sum_filter]
  apply sum_congr rfl
  intro i _
  rcases hv i with hi | hi <;> simp [hi]

theorem list_rows {K : Type*} (xs : List K) (make : K → ClientRow N) (v : Fin N → ℚ) :
    rowsValue v (xs.map make) = (xs.map (fun j => (make j).realized v)).sum := by
  induction xs with
  | nil => rfl
  | cons j js ih => simp [rowsValue,ih]

/-- The cost minimized by the controller has the correct physical row and
fee value on every vertex, including vertices obtained from shared bits. -/
theorem vertex_value (z : Option (Fin N)) (v : Fin N → ℚ) (hv : Vertex v) :
    (p.source z).value v = p.baseFee z + (∑ i, p.g*p.fee i*v i) + ∑ j, p.rowValue z v j := by
  rw [fast_input_value]
  change forecast v (stageTerms (p.baseFee z) p.fees ((p.rows z).map AlignedRow.expanded)) = _
  rw [stage_vertex _ _ _ v hv]
  have fee : linearValue v p.fees = ∑ i, p.g*p.fee i*v i := by
    rw [fees,list_linear,← List.sum_toFinset _ (List.nodup_finRange N),List.toFinset_finRange]
  rw [fee]
  congr 1
  unfold rows
  rw [List.map_map,list_rows,← List.sum_toFinset _ (List.nodup_finRange J),List.toFinset_finRange]
  apply sum_congr rfl
  intro j _
  simp only [Function.comp_apply,AlignedRow.expanded,ClientRow.realized,sites,List.map_map,
    Function.comp_def,SiteCoeff.asMass,SiteCoeff.asCost,rowValue]
  rw [p.eligible_linear z v (fun _ => p.g) hv j,
      p.eligible_linear z v (fun i => p.g*p.d j i) hv j]

end UFL.Controller.Data
