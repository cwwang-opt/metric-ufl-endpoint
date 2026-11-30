import UFL.WordTrace
import UFL.BinaryWords

/-! Converting an actual binary address to the unary cursor of the tape scan. -/
namespace UFL.WordStore

def doubleCursor : List Unit → List Unit × ℕ
  | [] => ([],0)
  | _::xs => let r := doubleCursor xs; (()::()::r.1,r.2+3)

theorem double_spec (xs : List Unit) :
    (doubleCursor xs).1.length=2*xs.length ∧ (doubleCursor xs).2=3*xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [doubleCursor,List.length_cons]
    omega

def decodeCursor : Word → List Unit × ℕ
  | [] => ([],0)
  | b::xs =>
    let t := decodeCursor xs
    let r := doubleCursor t.1
    (if b then ()::r.1 else r.1,t.2+r.2+3)

theorem decode_length (w : Word) : (decodeCursor w).1.length=BinaryWords.val w := by
  induction w with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [decodeCursor,double_spec,BinaryWords.val,BinaryWords.bit,ih,Nat.add_comm]

theorem decode_cells (w : Word) (M : ℕ) (hw : BinaryWords.val w ≤ M) :
    (decodeCursor w).2 ≤ w.length*(3*M+3) := by
  induction w with
  | nil => simp [decodeCursor]
  | cons b xs ih =>
    have hx : BinaryWords.val xs ≤ M := by simp only [BinaryWords.val] at hw; omega
    have h := ih hx
    simp only [decodeCursor,(double_spec _).2,decode_length,List.length_cons]
    rw [Nat.succ_mul _ (3*M+3)]
    omega

structure BinaryRequest where
  address : Word
  write : Option Word

def decodeRequest (r : BinaryRequest) : Request :=
  ⟨(decodeCursor r.address).1,r.write⟩

def prepareRequests : List BinaryRequest → List Request × ℕ
  | [] => ([],0)
  | r::rs =>
    let c := decodeCursor r.address
    let t := prepareRequests rs
    (⟨c.1,r.write⟩::t.1,c.2+t.2+1)

theorem prepare_spec (rs : List BinaryRequest) (K M : ℕ)
    (h : ∀ r∈rs,r.address.length ≤ K ∧ BinaryWords.val r.address ≤ M) :
    (prepareRequests rs).1=rs.map decodeRequest ∧ (prepareRequests rs).2 ≤ rs.length*(K*(3*M+3)+1) := by
  induction rs with
  | nil => simp [prepareRequests]
  | cons r rs ih =>
    obtain ⟨hk,hm⟩ := h r List.mem_cons_self
    obtain ⟨hv,ht⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hc := Nat.le_trans (decode_cells _ M hm) (Nat.mul_le_mul_right (3*M+3) hk)
    simp only [prepareRequests,List.map_cons,List.length_cons]
    rw [Nat.succ_mul _ (K*(3*M+3)+1)]
    exact ⟨congrArg (List.cons (decodeRequest r)) hv,by omega⟩

def runBinary (ops : List BinaryRequest) (s : Tape) : Execution :=
  let t := prepareRequests ops
  let x := execute t.1 s
  ⟨x.answers,x.finalTape,t.2+x.ticks⟩

theorem binary_execution_bound (M W K : ℕ) (ops : List BinaryRequest) (s : List Word)
    (capacity : s.length=M) (stored : ∀ w∈s,w.length ≤ W)
    (indices : ∀ r∈ops,r.address.length ≤ K ∧ BinaryWords.val r.address < M)
    (writes : ∀ r∈ops,∀ w∈r.write,w.length ≤ W) :
    ∃ ans final, Legal M W (ops.map decodeRequest) s ans final ∧
      (runBinary ops (wire s)).answers=ans ∧ (runBinary ops (wire s)).finalTape=wire final ∧
      (runBinary ops (wire s)).ticks ≤ ops.length*((K*(3*M+3)+1)+(4*(M*(W+1))+2*W+1)) := by
  obtain ⟨he,ht⟩ := prepare_spec ops K M (fun r hr => ⟨(indices r hr).1,Nat.le_of_lt (indices r hr).2⟩)
  have hi : ∀ r∈ops.map decodeRequest,r.cursor.length < M := by
    intro r hr; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    simpa only [decodeRequest,decode_length] using (indices q hq).2
  have hw : ∀ r∈ops.map decodeRequest,∀ w∈r.write,w.length ≤ W := by
    intro r hr; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr; exact writes q hq
  obtain ⟨a,t,h⟩ := legal_exists M W _ s capacity stored hi hw
  obtain ⟨ha,hs,hc⟩ := execution_bound h
  rw [List.length_map] at hc
  refine ⟨a,t,h,?_,?_,?_⟩
  · simpa only [runBinary,he] using ha
  · simpa only [runBinary,he] using hs
  · simpa only [runBinary,he,Nat.mul_add ops.length (K*(3*M+3)+1) (4*(M*(W+1))+2*W+1)] using
      Nat.add_le_add ht hc

#print axioms binary_execution_bound
end UFL.WordStore
