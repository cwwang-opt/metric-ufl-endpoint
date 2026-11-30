import UFL.PhysicalColumn
import UFL.BoundarySortWork

/-! Serialize and reconstruct every constructor of the physical column formula.
    The list passes for the precomputed knot/candidate table and the active
    order expose the other finite ingredient sizes independently of heights. -/
namespace UFL.ColumnAssembly
open UFL.ScalarProgram UFL.TaperProgram UFL.CompiledColumn UFL.CompiledTaper

inductive Token where
  | operand (v : ℚ)
  | gate (op : Gate)

def emit : Expr → List Token → List Token
  | .input q,tail => .operand q::tail
  | .node op x y,tail => emit x (emit y (.gate op::tail))

def parse : List Token → List Expr → Option (List Expr)
  | [],s => some s
  | .operand q::t,s => parse t (.input q::s)
  | .gate op::t,y::x::post => parse t (.node op x y::post)
  | .gate _::_,_ => none

theorem serialize (e : Expr) (t : List Token) (s : List Expr) :
    parse (emit e t) s=parse t (e::s) ∧ (emit e t).length=size e+t.length := by
  induction e generalizing t s with
  | input q => exact ⟨rfl,by simp [emit,size,Nat.add_comm]⟩
  | node op x y hx hy =>
    refine ⟨?_,?_⟩
    · simp only [emit,(hx _ _).1,(hy _ _).1,parse]
    · simp only [emit,(hx _ s).2,(hy _ s).2,List.length_cons,size]; omega

structure Assembly where
  tree : Expr
  nodes : ℕ
  distanceReads : ℕ
  listSlots : ℕ

def assemble (g P : ℚ) (d : I → ℚ) (sites : List I) (z : Bool) (i : I) : Assembly :=
  let ks := knots P d sites
  let pairs := ks.flatMap (fun a ↦ ks.map (root g P d sites a))
  let c := ks++pairs
  let m := colocated g d sites
  let expr := Expr.node .add (.node .mul m (.input (if z then 1 else 0)))
    (.node .mul (.node .sub (.input 1) m) (marginal P (d i) (best g P d sites c)))
  let tape := emit expr []
  let decoded := ((parse tape []).getD []).headD (.input 0)
  let n := sites.length
  -- Three site traversals for knots, two per pair, one for each candidate
  -- mass, one for colocatedness, and one final selected-site lookup.
  let reads := 3*n+2*(pairs.length*n)+c.length*n+n+1
  -- Lists supporting the two knot maps, candidate pairs/append and best.
  let ls := 3*n+3*ks.length+3*pairs.length+2*c.length
  ⟨decoded,tape.length,reads,ls⟩

def gaps (N : ℕ) :=
  let K := knotCount N
  let C := K+K*K
  3*N+2*(K*K*N)+C*N+N+1

def lists (N : ℕ) :=
  let K := knotCount N
  3*N+3*K+3*(K*K)+2*(K+K*K)

theorem assembly (g P : ℚ) (d : I → ℚ) (sites : List I) (z : Bool) (i : I) :
    let x := assemble g P d sites z i
    x.tree=program g P d sites z i ∧ x.nodes=size x.tree ∧ x.nodes ≤ CompiledColumn.lengthBound sites.length ∧
      x.distanceReads=gaps sites.length ∧ x.listSlots=lists sites.length := by
  let ks := knots P d sites
  let pairs := ks.flatMap (fun a ↦ ks.map (root g P d sites a))
  let c := ks++pairs
  let e := program g P d sites z i
  have hk : ks.length=knotCount sites.length := knot_count _ _ _
  have hc : c.length=knotCount sites.length+knotCount sites.length*knotCount sites.length := candidate_count _ _ _ _
  have hp : pairs.length=knotCount sites.length*knotCount sites.length := by
    change (ks++pairs).length=_ at hc; rw [List.length_append,hk] at hc; omega
  have parsed : parse (emit e []) []=some [e] := (serialize e [] []).1
  have sizeEq : (emit e []).length=size e := by simpa using (serialize e [] []).2
  change ((parse (emit e []) []).getD []).headD _=e ∧ _ ∧ _ ∧ _ ∧ _
  dsimp only [assemble]
  change ((parse (emit e []) []).getD []).headD _=e ∧ (emit e []).length=size (((parse (emit e []) []).getD []).headD _) ∧
    (emit e []).length ≤ _ ∧ 3*sites.length+2*(pairs.length*sites.length)+c.length*sites.length+sites.length+1=_ ∧
    3*sites.length+3*ks.length+3*pairs.length+2*c.length=_
  rw [parsed,sizeEq,hp,hc,hk]
  exact ⟨rfl,rfl,program_size _ _ _ _ _ _,rfl,rfl⟩

/-- All cells of the materialized graph may rebuild their own order. The bound
    even tolerates an independent full sort and traversal per distance read. -/
def perCell (N : ℕ) :=
  let get := N^2+2*N+1
  2*CompiledColumn.lengthBound N+lists N+(gaps N+4*N+3)*get

def tariff (moved reads ls sorted n : ℕ) :=
  2*moved+ls+(reads+4*n+3)*(sorted+2*n+1)

theorem physical [LinearOrder I] (A : Finset I) (rep : List I) (hr : (rep:Multiset I)=A.val)
    (g P : ℚ) (d : I → ℚ) (z : Bool) (i : I) :
    let sorted := BoundarySortWork.sortMeter (fun a b : I ↦ decide (a≤b)) rep
    let x := assemble g P d sorted.1 z i
    sorted.1=A.sort (·≤·) ∧ x.tree=program g P d (A.sort (·≤·)) z i ∧
      tariff x.nodes x.distanceReads x.listSlots sorted.2 A.card ≤ perCell A.card := by
  let sorted := BoundarySortWork.sortMeter (fun a b : I ↦ decide (a≤b)) rep
  let x := assemble g P d sorted.1 z i
  obtain ⟨hs,hb⟩ := BoundarySortWork.finite_spec A rep hr
  have length : sorted.1.length=A.card := by rw [show sorted.1=_ from hs]; simp
  obtain ⟨ht,_,hn,hg,hl⟩ := assembly g P d sorted.1 z i
  refine ⟨hs,ht.trans (congrArg (fun ls ↦ program g P d ls z i) hs),?_⟩
  change tariff x.nodes x.distanceReads x.listSlots sorted.2 A.card ≤ _
  change x.nodes ≤ _ at hn
  change x.distanceReads=_ at hg
  change x.listSlots=_ at hl
  rw [length] at hn hg hl
  have hsrt : sorted.2 ≤ A.card^2 := hb
  unfold tariff perCell; rw [hg,hl]; dsimp only; gcongr

end UFL.ColumnAssembly
