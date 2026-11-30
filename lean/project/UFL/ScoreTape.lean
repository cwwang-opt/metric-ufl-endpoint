import UFL.BitTapeStore

/-! Exact residual-vector addresses of the physical fee and customer score
    tree, with a streaming substitution from flat-tape answer words. -/
namespace UFL.ScoreTape
open UFL.ScoreOperands UFL.DeRand UFL.BinaryChooser UFL.RunHeights UFL.ArrayChooser UFL.WordStore
open UFL.BitTapeStore UFL.RationalStorage UFL.Controller UFL.RationalSetupCost UFL.StepCounts

inductive Tree (N : ℕ) where
  | lit (q : ℚ)
  | index (i : Fin N)
  | node (op : Op) (x y : Tree N)

def subst (v : DeRand.Vector N) : Tree N → ScoreOperands.Tree
  | .lit q => .lit q
  | .index i => .lit (v i)
  | .node op x y => .node op (subst v x) (subst v y)

def keys : Tree N → List (Fin N)
  | .lit _ => []
  | .index i => [i]
  | .node _ x y => keys x++keys y

def refill : Tree N → List ℚ → ScoreOperands.Tree × List ℚ
  | .lit q,tail => (.lit q,tail)
  | .index _,q::tail => (.lit q,tail)
  | .index _,[] => (.lit 0,[])
  | .node op x y,ls => let a := refill x ls; let b := refill y a.2; (.node op a.1 b.1,b.2)

theorem refilled (v : DeRand.Vector N) (t : Tree N) (tail : List ℚ) :
    refill t ((keys t).map v++tail)=(subst v t,tail) := by
  induction t generalizing tail with
  | lit q => rfl
  | index i => rfl
  | node op x y ix iy => simp only [keys,List.map_append,List.append_assoc,refill,ix,iy,subst]

theorem lookup_count (v : DeRand.Vector N) (e : Tree N) :
    (keys e).length ≤ (ScoreOperands.eval (subst v e)).ops+1 := by
  induction e with
  | lit q => exact Nat.zero_le _
  | index i => exact le_rfl
  | node op x y ihx ihy =>
    cases op <;> simp only [keys,List.length_append,subst,ScoreOperands.eval,add,sub,mul] <;> omega

def linear : List (Weight N) → Tree N
  | [] => .lit 0
  | (i,c)::xs => .node .add (.node .mul (.lit c) (.index i)) (linear xs)

def diagonal : List (SiteCoeff N) → Tree N
  | [] => .lit 0
  | a::xs => let p := Tree.index a.site
             .node .add (.node .mul (.node .mul (.node .mul (.lit a.mass) (.lit a.cost)) p)
               (.node .sub (.lit 1) p)) (diagonal xs)

def row (r : AlignedRow N) : Tree N :=
  let y := linear (r.sites.map SiteCoeff.asMass)
  let V := linear (r.sites.map SiteCoeff.asCost)
  .node .add (.node .add (.node .add (.lit r.backup) (.node .mul (.lit r.intercept) V))
    (.node .mul (.node .sub (.lit r.tail) (.lit r.backup)) y))
    (.node .mul (.lit r.slope) (.node .add (.node .mul y V) (diagonal r.sites)))

def batch : List (AlignedRow N) → Tree N
  | [] => .lit 0
  | r::rs => .node .add (row r) (batch rs)

def source (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) : Tree N :=
  .node .add (.node .add (.lit (p.baseFee z)) (linear ((List.finRange N).map (fun i ↦ (feeData p u hp i).1))))
    (batch ((List.finRange J).map (fun j ↦ (rowData p u hp z j).1)))

theorem linear_eq (v : DeRand.Vector N) (xs : List (Weight N)) : subst v (linear xs)=linTree v xs := by
  induction xs with | nil => rfl | cons x xs ih => cases x; simp [linear,subst,linTree,ih]

theorem diagonal_eq (v : DeRand.Vector N) (xs : List (SiteCoeff N)) : subst v (diagonal xs)=diagTree v xs := by
  induction xs <;> simp [diagonal,subst,diagTree, *]

theorem batch_eq (v : DeRand.Vector N) (rs : List (AlignedRow N)) : subst v (batch rs)=rowsTree v rs := by
  induction rs <;> simp [batch,row,subst,rowsTree,rowTree,linear_eq,diagonal_eq, *]

theorem source_eq (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) (v : DeRand.Vector N) :
    subst v (source p u hp z)=preparedTree p u hp z v := by
  simp only [source,subst,linear_eq,batch_eq,preparedTree,stageTree]

theorem finite (p : Data N J) (u : ℕ) (hp : Bounded p u) (z : Option (Fin N)) (v : DeRand.Vector N) :
    (keys (source p u hp z)).length ≤ scoreCost N J N+1 := by
  have h := lookup_count v (source p u hp z)
  rw [source_eq,prepared_tree_eq,PhysicalOperands.objectiveTree,stage_tree_eval] at h
  have hb := (stage_spec (p.baseFee z) p.fees (p.rows z) v N (fun r hr ↦ by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr; exact RunCounts.sites_length p z j)).2
  exact h.trans (Nat.add_le_add_right (by simpa [Data.fees,Data.rows] using hb) 1)

structure Built (ideal : ScoreOperands.Tree) (bound : ℕ) where
  tree : ScoreOperands.Tree
  ticks : ℕ
  same : tree=ideal
  limited : ticks ≤ bound

@[noinline] def build (e : Tree N) (v : Bits N b) (s : Stored v.array b) :
    Built (subst (read v.array) e) ((keys e).length*charge N b) := by
  let ids := keys e
  let f := fun i ↦ encodeField (b+1) (read v.array i)
  let out := runBinary (ids.map CachedReadTrace.address) s.tape
  have h := CachedReadTrace.reads ids f (2*(b+1)+1) (fun i ↦ (RationalStorage.width _ _).le)
  have hans : out.answers=ids.map f := by change (runBinary _ s.tape).answers=_; rw [s.correct]; exact h.1
  let ws := out.answers.toArray
  have len : ws.size=ids.length := by simp [ws,hans]
  let get (k : Fin ids.length) := ws[k.val]'(by rw [len]; exact k.isLt)
  have hd (k : Fin ids.length) : decodeField (b+1) (get k)=
      ((read v.array (ids.get k)).num,(read v.array (ids.get k)).den) := by
    simp only [get,ws,List.getElem_toArray,hans,List.getElem_map,f]
    exact recover _ _ (RationalTreeCost.strict_fits (v.bounded _))
  let vals := List.ofFn (fun k ↦ unpack b (get k) (read v.array (ids.get k)) (hd k))
  have hv : vals=ids.map (read v.array) := by
    simp only [vals,unpack_value,List.ofFn_eq_map]
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map (read v.array)) (List.map_get_finRange ids)
  let result := refill e vals
  have he : result.1=subst (read v.array) e := by
    change (refill e vals).1=_; rw [hv]
    simpa only [List.append_nil] using congrArg Prod.fst (refilled (read v.array) e [])
  have hb : out.ticks ≤ (keys e).length*charge N b := by
    change (runBinary _ s.tape).ticks ≤ _
    rw [s.correct]
    simpa only [charge,BitTapeStore.repr,f,ids] using h.2.2
  exact ⟨result.1,out.ticks,he,hb⟩

structure Price (target : ℚ) (a w : ℕ) where
  value : ℚ
  binary : ℕ
  ticks : ℕ
  correct : value=target
  binary_le : binary ≤ a
  ticks_le : ticks ≤ w

def lookupFee (N J u : ℕ) := (scoreCost N J N+1)*charge N (2*u+1)

@[noinline] def price (p : Data N J) (u M : ℕ) (hp : Bounded p u) (hN : N ≤ M)
    (z : Option (Fin N)) (v : Bits N (2*u+1)) (s : Stored v.array (2*u+1)) :
    Price ((p.source z).value (read v.array)) (scoreBudget N J M u) (lookupFee N J u) := by
  let H := PhysicalOperands.objectiveWidth M J u
  let q := build (source p u hp z) v s
  have eq : q.tree=preparedTree p u hp z (read v.array) := q.same.trans (source_eq _ _ _ _ _)
  have bound : All H q.tree := by
    rw [eq,prepared_tree_eq]; exact PhysicalOperands.objective_peak p u M hp hN z _ v.bounded
  let ans := RationalTreeCost.execute H q.tree bound
  let c := dataCells p u hp z
  have spec (e : ScoreOperands.Tree) (he : e=preparedTree p u hp z (read v.array)) (h : All H e) :
      (RationalTreeCost.execute H e h).value=(p.source z).value (read v.array) ∧
      c+(RationalTreeCost.execute H e h).cells ≤ prepBudget N J u+scoreCost N J N*RationalWork.allowance (H+1) := by
    subst e; obtain ⟨_,hv,hc⟩ := prepared_evaluation p u M hp hN z _ v.bounded; exact ⟨hv,hc⟩
  obtain ⟨hv,hc⟩ := spec q.tree eq bound
  have hc' : c ≤ prepBudget N J u := (prepared_source p u hp z).2.2
  have hb : 2*c+ans.cells ≤ scoreBudget N J M u := by
    change c+ans.cells ≤ _ at hc
    unfold scoreBudget; change _ ≤ 2*prepBudget N J u+scoreCost N J N*RationalWork.allowance (H+1); omega
  exact ⟨ans.value,2*c+ans.cells,q.ticks,hv,hb,q.limited.trans
    (Nat.mul_le_mul_right _ (finite p u hp z (read v.array)))⟩

end UFL.ScoreTape
