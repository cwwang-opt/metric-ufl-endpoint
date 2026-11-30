import UFL.WordStore

namespace UFL.WordStore

structure Request where
  cursor : List Unit
  write : Option Word

structure Execution where
  answers : List Word
  finalTape : Tape
  ticks : ℕ

def execute : List Request → Tape → Execution
  | [],s => ⟨[],s,0⟩
  | req::xs,s =>
    let r := access req.cursor req.write s
    let t := execute xs r.tape
    ⟨r.old::t.answers,t.finalTape,r.ticks+t.ticks+1⟩

/-- A specification of a sequence of accesses to a store of at most M fields,
    each of at most W bits. A trace includes the values actually read. -/
inductive Legal (M W : ℕ) : List Request → List Word → List Word → List Word → Prop
  | done (s) : Legal M W [] s [] s
  | step (pre : List Word) (w : Word) (suffix : List Word) (new : Option Word)
      {xs : List Request} {answers final : List Word}
      (capacity : (pre++w::suffix).length ≤ M)
      (stored : ∀ x∈pre++w::suffix,x.length ≤ W)
      (writing : (new.getD w).length ≤ W)
      (tail : Legal M W xs (pre++new.getD w::suffix) answers final) :
      Legal M W (⟨List.replicate pre.length (),new⟩::xs) (pre++w::suffix) (w::answers) final

theorem execution_bound {M W : ℕ} {ops : List Request} {s answers final : List Word}
    (valid : Legal M W ops s answers final) :
    let out := execute ops (wire s)
    out.answers=answers ∧ out.finalTape=wire final ∧
      out.ticks ≤ ops.length*(4*(M*(W+1))+2*W+1) := by
  induction valid with
  | done s => simp [execute]
  | step pre w suffix new cap bounded write tail ih =>
    let req : Request := ⟨List.replicate pre.length (),new⟩
    have ho := access_at pre w suffix new
    have hc := access_bound pre w suffix new M W cap bounded write
    obtain ⟨ha,hf,ht⟩ := ih
    simp only [execute,ho,List.length_cons]
    rw [ho] at hc
    refine ⟨congrArg (List.cons w) ha,hf,?_⟩
    rw [Nat.succ_mul _ (4*(M*(W+1))+2*W+1)]
    dsimp only at hc ⊢
    omega

theorem cursor_eq (xs : List Unit) : xs=List.replicate xs.length () := by
  induction xs with
  | nil => rfl
  | cons u xs ih => cases u; simp only [List.length_cons,List.replicate_succ]; exact congrArg (List.cons ()) ih

/-- Any sequence of in-range accesses with width-bounded writes has such a
    trace. Its validity does not require knowing the responses in advance. -/
theorem legal_exists (M W : ℕ) (ops : List Request) (s : List Word)
    (capacity : s.length=M) (stored : ∀ w∈s,w.length ≤ W)
    (indices : ∀ r∈ops,r.cursor.length < M)
    (writes : ∀ r∈ops,∀ w∈r.write,w.length ≤ W) :
    ∃ answers final,Legal M W ops s answers final := by
  induction ops generalizing s with
  | nil => exact ⟨[],s,.done s⟩
  | cons r rs ih =>
    let i := r.cursor.length
    have hi : i < s.length := capacity ▸ (indices r List.mem_cons_self)
    let pre := s.take i
    let after := s.drop (i+1)
    let w := s[i]
    have split : pre++w::after=s := by
      dsimp only [pre,w,after]
      rw [List.getElem_cons_drop,List.take_append_drop]
    have plen : pre.length=i := by simp [pre,Nat.min_eq_left (Nat.le_of_lt hi)]
    have cm : (pre++w::after).length=M := split ▸ capacity
    have wm : ∀ x∈pre++w::after,x.length ≤ W := split ▸ stored
    have fresh : (r.write.getD w).length ≤ W := by
      cases he : r.write with
      | none => exact stored w (List.getElem_mem hi)
      | some val => exact writes r List.mem_cons_self val (by simp [he])
    have updated : (pre++r.write.getD w::after).length=M := by simpa only [List.length_append,List.length_cons] using cm
    have nw : ∀ x∈pre++r.write.getD w::after,x.length ≤ W := by
      intro x hx
      rcases List.mem_append.mp hx with hp | hc
      · exact wm x (List.mem_append.mpr (.inl hp))
      · rcases List.mem_cons.mp hc with h | h
        · exact h ▸ fresh
        · exact wm x (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h)))
    obtain ⟨ans,f,t⟩ := ih _ updated nw (fun q h => indices q (List.mem_cons_of_mem _ h))
      (fun q h => writes q (List.mem_cons_of_mem _ h))
    refine ⟨w::ans,f,?_⟩
    have small : (pre++w::after).length ≤ M := by omega
    have cert := Legal.step pre w after r.write small wm fresh t
    have cur : List.replicate pre.length ()=r.cursor := by rw [plen]; exact (cursor_eq r.cursor).symm
    simpa only [cur,split] using cert

#print axioms execution_bound
#print axioms legal_exists
end UFL.WordStore
