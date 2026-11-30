import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

/-! A flat, delimited binary store. An access reads the old field and copies the
    entire updated stream, including the untouched suffix. The unary cursor
    advances once per delimiter. No operation inside the scan indexes an array. -/
namespace UFL.WordStore

abbrev Word := List Bool
inductive Cell where
  | bit (value : Bool)
  | stop
  deriving DecidableEq
abbrev Tape := List Cell

def prepend (w : Word) (s : Tape) : Tape := w.map Cell.bit ++ Cell.stop :: s

def wire : List Word → Tape
  | [] => []
  | w::rest => prepend w (wire rest)

structure Cut where
  field : Word
  rest : Tape
  ticks : ℕ

def cut : Tape → Cut
  | [] => ⟨[],[],0⟩
  | .stop::xs => ⟨[],xs,1⟩
  | .bit b::xs =>
    let r := cut xs
    ⟨b::r.field,r.rest,r.ticks+2⟩

theorem cut_prepend (w : Word) (s : Tape) :
    cut (prepend w s)=⟨w,s,2*w.length+1⟩ := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
    change Cut.mk (b::(cut (prepend ws s)).field) (cut (prepend ws s)).rest
      ((cut (prepend ws s)).ticks+2) = _
    rw [ih]
    simp only [List.length_cons]
    congr 1

def emit : Word → Tape → Tape × ℕ
  | [],s => (.stop::s,1)
  | b::xs,s =>
    let r := emit xs s
    (.bit b::r.1,r.2+2)

theorem emit_spec (w : Word) (s : Tape) : emit w s=(prepend w s,2*w.length+1) := by
  induction w with
  | nil => rfl
  | cons b xs ih =>
    change (Cell.bit b::(emit xs s).1,(emit xs s).2+2)=_
    rw [ih]
    apply Prod.ext
    · rfl
    · simp only [List.length_cons]; omega

def copy : Tape → Tape × ℕ
  | [] => ([],0)
  | c::cs => let r := copy cs; (c::r.1,r.2+2)

theorem copy_spec (s : Tape) : copy s=(s,2*s.length) := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp [copy,ih,Nat.mul_add]

structure Access where
  old : Word
  tape : Tape
  ticks : ℕ

def access : List Unit → Option Word → Tape → Access
  | [],new,s =>
    let t := cut s
    let suffix := copy t.rest
    let out := emit (new.getD t.field) suffix.1
    ⟨t.field,out.1,t.ticks+suffix.2+out.2+2⟩
  | _::addr,new,s =>
    let t := cut s
    let r := access addr new t.rest
    let out := emit t.field r.tape
    ⟨r.old,out.1,t.ticks+r.ticks+out.2+2⟩

theorem prepend_length (w : Word) (s : Tape) : (prepend w s).length=w.length+1+s.length := by
  simp [prepend]; omega

/-- A valid address can be supplied by its prefix. Both reads and writes specify
    the entire resulting tape and account for traversal on the actual input. -/
theorem access_at (pre : List Word) (w : Word) (suffix : List Word) (new : Option Word) :
    access (List.replicate pre.length ()) new (wire (pre ++ w::suffix)) =
      ⟨w,wire (pre ++ new.getD w::suffix),
        4*(wire pre).length+2*w.length+2*(new.getD w).length+2*(wire suffix).length+4⟩ := by
  induction pre with
  | nil =>
    simp only [List.length_nil,List.replicate_zero,List.nil_append,wire,access,cut_prepend,
      copy_spec,emit_spec]
    congr 1 <;> omega
  | cons b bs ih =>
    simp only [List.length_cons,List.replicate_succ,List.cons_append,wire,access,cut_prepend,ih,
      emit_spec,prepend_length]
    congr 1 <;> omega

theorem wire_bound (xs : List Word) (W : ℕ) (h : ∀ w ∈ xs, w.length ≤ W) :
    (wire xs).length ≤ xs.length*(W+1) := by
  induction xs with
  | nil => simp [wire]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    rw [wire,prepend_length,List.length_cons,Nat.succ_mul]
    omega

theorem wire_append_length (xs ys : List Word) :
    (wire (xs++ys)).length=(wire xs).length+(wire ys).length := by
  induction xs with
  | nil => simp [wire]
  | cons x xs ih => simp only [List.cons_append,wire,prepend_length,ih,Nat.add_assoc]

theorem access_bound (pre : List Word) (w : Word) (suffix : List Word) (new : Option Word)
    (M W : ℕ) (hM : (pre++w::suffix).length ≤ M)
    (hW : ∀ v ∈ pre++w::suffix, v.length ≤ W) (hnew : (new.getD w).length ≤ W) :
    (access (List.replicate pre.length ()) new (wire (pre++w::suffix))).ticks ≤ 4*(M*(W+1))+2*W := by
  have h := Nat.le_trans (wire_bound _ _ hW) (Nat.mul_le_mul_right _ hM)
  rw [wire_append_length,wire,prepend_length] at h
  rw [access_at]
  change 4*(wire pre).length+2*w.length+2*(new.getD w).length+2*(wire suffix).length+4 ≤ _
  omega

#print axioms access_at
#print axioms access_bound
end UFL.WordStore
