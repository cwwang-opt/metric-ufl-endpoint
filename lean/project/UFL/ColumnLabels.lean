import UFL.ColumnAssembly

/-! Build the existing column formula with distinct symbolic input identities.
    Relabeling the literal fields commutes with every knot and every candidate.
    The live distance table is consulted only while traversing the finite
    materialized tree, with at most one lookup per constructor. -/
namespace UFL.ColumnLabels
open UFL.ScalarProgram UFL.TaperProgram UFL.CompiledColumn

def rewriteInputs (f : ℚ → ℚ) : Expr → Expr
  | .input q => .input (f q)
  | .node op x y => .node op (rewriteInputs f x) (rewriteInputs f y)

theorem total_map (f : ℚ → ℚ) (h0 : f 0=0) (v : I → Expr) (xs : List I) :
    rewriteInputs f (total v xs)=total (fun i ↦ rewriteInputs f (v i)) xs := by
  induction xs <;> simp [total,rewriteInputs,h0, *]

theorem knot_map (f : ℚ → ℚ) (h0 : f 0=0) (h1 : f 1=1) (P : ℚ) (d : I → ℚ) (xs : List I) :
    (knots P d xs).map (rewriteInputs f)=knots (f P) (fun i ↦ f (d i)) xs := by
  simp only [knots,List.map_cons,List.map_append,List.map_map,Function.comp_def,rewriteInputs,h0,h1,total_map f h0]

theorem root_map (f : ℚ → ℚ) (h0 : f 0=0) (h1 : f 1=1) (h2 : f 2=2) (g P : ℚ) (d : I → ℚ)
    (xs : List I) (x y : Expr) :
    rewriteInputs f (root g P d xs x y)=root (f g) (f P) (fun i ↦ f (d i)) xs (rewriteInputs f x) (rewriteInputs f y) := by
  simp only [root,a,b,middle,lower,rewriteInputs,total_map f h0,h1,h2]

theorem all_candidates (f : ℚ → ℚ) (h0 : f 0=0) (h1 : f 1=1) (h2 : f 2=2) (g P : ℚ) (d : I → ℚ)
    (xs : List I) :
    (candidates g P d xs).map (rewriteInputs f) = candidates (f g) (f P) (fun i ↦ f (d i)) xs := by
  let ks := knots P d xs
  have h := knot_map f h0 h1 P d xs
  simp only [candidates,List.map_append,←h,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,root_map f h0 h1 h2]

theorem accept_map (f : ℚ → ℚ) (h0 : f 0=0) (h1 : f 1=1) (g P : ℚ) (d : I → ℚ)
    (xs : List I) (q : Expr) :
    rewriteInputs f (accepted g P d xs q)=accepted (f g) (f P) (fun i ↦ f (d i)) xs (rewriteInputs f q) := by
  simp only [accepted,mass,marginal,rewriteInputs,total_map f h0,h0,h1]

theorem best_map (f : ℚ → ℚ) (h0 : f 0=0) (h1 : f 1=1) (g P : ℚ) (d : I → ℚ)
    (xs : List I) (cs : List Expr) :
    rewriteInputs f (best g P d xs cs)=best (f g) (f P) (fun i ↦ f (d i)) xs (cs.map (rewriteInputs f)) := by
  induction cs <;> simp [best,List.map_cons,rewriteInputs,accept_map f h0 h1,h0, *]

theorem natural (f : ℚ → ℚ) (h0 : f 0=0) (h1 : f 1=1) (h2 : f 2=2) (g P : ℚ) (d : I → ℚ)
    (xs : List I) (z : Bool) (i : I) :
    rewriteInputs f (program g P d xs z i)=program (f g) (f P) (fun i ↦ f (d i)) xs z i := by
  have hsearch : rewriteInputs f (search g P d xs)=search (f g) (f P) (fun i ↦ f (d i)) xs := by
    simp only [search,best_map f h0 h1,all_candidates f h0 h1 h2]
  cases z <;> simp [program,colocated,equalZero,marginal,rewriteInputs,total_map f h0,hsearch,h0,h1]

def label (i : Fin N) : ℚ := (5+i.val : ℕ)

def resolve (g P : ℚ) (d : Fin N → ℚ) (q : ℚ) : ℚ × ℕ :=
  if q<3 then (q,0) else if q=3 then (g,0) else if q=4 then (P,0) else
    let k := q.num.toNat-5
    if hk : k < N then
      let i : Fin N := ⟨k,hk⟩
      if label i=q then (d i,1) else (q,0)
    else (q,0)

theorem fixed (g P : ℚ) (d : Fin N → ℚ) :
    (resolve g P d 0).1=0 ∧ (resolve g P d 1).1=1 ∧ (resolve g P d 2).1=2 ∧
    (resolve g P d 3).1=g ∧ (resolve g P d 4).1=P := by
  norm_num [resolve]

theorem indexed (g P : ℚ) (d : Fin N → ℚ) (i : Fin N) : resolve g P d (label i)=(d i,1) := by
  have lo : 5 ≤ label i := by unfold label; exact_mod_cast (Nat.le_add_right 5 i.val)
  have k : (label i).num.toNat-5=i.val := by simp only [label,Rat.num_natCast,Int.toNat_natCast,Nat.add_sub_cancel_left]
  simp only [resolve,show ¬label i < 3 by linarith,show label i ≠ 3 by linarith,show label i ≠ 4 by linarith,ite_false,k,
    dif_pos i.isLt,Fin.eta,ite_true]

/-- Each visit resolves and copies its operand once, also recording the exact
    number of times the supplied distance accessor is actually called. -/
def fill (g P : ℚ) (d : Fin N → ℚ) : Expr → Expr × ℕ
  | .input q => let x := resolve g P d q; (.input x.1,x.2)
  | .node op x y => let a := fill g P d x; let b := fill g P d y; (.node op a.1 b.1,a.2+b.2)

theorem count_independent (g P a b : ℚ) (d : Fin N → ℚ) (e : Expr) :
    (fill g P d e).2=(fill a b d e).2 := by
  induction e with
  | input q => simp only [fill,resolve]; split_ifs <;> rfl
  | node op x y hx hy => simp only [fill,hx,hy]

theorem fill_spec (g P : ℚ) (d : Fin N → ℚ) (e : Expr) :
    (fill g P d e).1=rewriteInputs (fun q ↦ (resolve g P d q).1) e ∧
      (fill g P d e).2 ≤ size e := by
  induction e with
  | input q => refine ⟨rfl,?_⟩; simp only [fill,size,resolve]; split_ifs <;> norm_num
  | node op x y hx hy =>
    refine ⟨by simp only [fill,rewriteInputs,hx.1,hy.1],?_⟩
    change (fill g P d x).2+(fill g P d y).2 ≤ size x+size y+1
    omega

def column (g P : ℚ) (d : Fin N → ℚ) (xs : List (Fin N)) (z : Bool) (i : Fin N) :=
  fill g P d (program 3 4 label xs z i)

theorem column_spec (g P : ℚ) (d : Fin N → ℚ) (xs : List (Fin N)) (z : Bool) (i : Fin N) :
    (column g P d xs z i).1=program g P d xs z i ∧
    (column g P d xs z i).2 ≤ CompiledColumn.lengthBound xs.length := by
  let f := fun q ↦ (resolve g P d q).1
  obtain ⟨h0,h1,h2,h3,h4⟩ := fixed g P d
  change f 3=g at h3
  change f 4=P at h4
  have hd : (fun k ↦ f (label k))=d := funext (fun k ↦ congrArg Prod.fst (indexed g P d k))
  obtain ⟨he,hb⟩ := fill_spec g P d (program 3 4 label xs z i)
  have hn := natural f h0 h1 h2 3 4 label xs z i
  exact ⟨(he.trans hn).trans (by change program _ _ (fun k ↦ f (label k)) _ _ _=_; rw [hd,h3,h4]),
    hb.trans (program_size _ _ _ _ _ _)⟩

theorem tagged {I : Type*} (g P : ℚ) (d : Fin N → ℚ) (tag : I → Fin N) (xs : List I) (z : Bool) (i : I) :
    let shape := program 3 4 (fun j ↦ label (tag j)) xs z i
    (fill g P d shape).1=program g P (fun j ↦ d (tag j)) xs z i ∧
    (fill g P d shape).2 ≤ CompiledColumn.lengthBound xs.length := by
  let f := fun q ↦ (resolve g P d q).1
  obtain ⟨h0,h1,h2,h3,h4⟩ := fixed g P d
  change f 3=g at h3
  change f 4=P at h4
  have hd : (fun k ↦ f (label (tag k)))=(fun k ↦ d (tag k)) := funext (fun k ↦ congrArg Prod.fst (indexed g P d (tag k)))
  obtain ⟨he,hb⟩ := fill_spec g P d (program 3 4 (fun j ↦ label (tag j)) xs z i)
  have hn := natural f h0 h1 h2 3 4 (fun j ↦ label (tag j)) xs z i
  exact ⟨(he.trans hn).trans (by change program _ _ (fun k ↦ f (label (tag k))) _ _ _=_; rw [hd,h3,h4]),
    hb.trans (program_size _ _ _ _ _ _)⟩

end UFL.ColumnLabels
