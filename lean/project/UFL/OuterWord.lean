import UFL.ScalarProgram
import UFL.SlotKernels
import UFL.BoundaryMeter

/-! A scalar expression carries its computed value, a certified length ceiling, and
    the cost of obtaining its leaves. Input reads can use actual sequential list fetches. -/
namespace UFL.OuterWord
open UFL.ScalarProgram UFL.ScoreBits UFL.RatHeight UFL.BoundaryMeter

structure Form (b A : ℕ) (q : ℚ) (k : ℕ) where
  code : Expr
  reads : ℕ
  denotes : value code = q
  small : Leaves b code
  length_le : size code ≤ k
  reads_le : reads ≤ k*A

def constant {b A} (q : ℚ) (h : Fits q b) : Form b A q 1 :=
  ⟨.input q,0,rfl,h,Nat.le_refl _,Nat.zero_le _⟩

def node {b A x y k l} (op : Gate) (f : Form b A x k) (g : Form b A y l) :
    Form b A (gate op x y) (k+l+1) :=
  ⟨.node op f.code g.code,f.reads+g.reads,by simp only [value,f.denotes,g.denotes],
    ⟨f.small,g.small⟩,Nat.add_le_add_right (Nat.add_le_add f.length_le g.length_le) 1,by
      have h := Nat.add_le_add f.reads_le g.reads_le
      rw [←Nat.add_mul] at h
      exact h.trans (Nat.mul_le_mul_right A (Nat.le_succ _))⟩

def grow {b A x k l} (f : Form b A x k) (h : k ≤ l) : Form b A x l :=
  ⟨f.code,f.reads,f.denotes,f.small,f.length_le.trans h,f.reads_le.trans (Nat.mul_le_mul_right A h)⟩

def budget (b A k : ℕ) := k*A + k*ScalarProgram.perGate (k*(b+1)) + k*(4*(k*(b+1)+1))

def eval {b A x k} (f : Form b A x k) : Work ℚ :=
  let h := Nat.mul_le_mul_right (b+1) f.length_le
  let t := execute b (k*(b+1)) f.code f.small h
  ⟨t.value,f.reads+t.cells+size f.code*(4*(k*(b+1)+1))⟩

theorem eval_spec {b A x k} (f : Form b A x k) :
    (eval f).value=x ∧ (eval f).ticks ≤ budget b A k := by
  let h := Nat.mul_le_mul_right (b+1) f.length_le
  let t := execute b (k*(b+1)) f.code f.small h
  have hc := (execute_cost b _ f.code f.small h).trans (Nat.mul_le_mul_right _ f.length_le)
  exact ⟨t.correct.trans f.denotes,Nat.add_le_add (Nat.add_le_add f.reads_le hc) (Nat.mul_le_mul_right _ f.length_le)⟩

def test {b A x y k l} (f : Form b A x k) (g : Form b A y l) : Work Bool :=
  let t := eval (node .flag f g)
  ⟨decide (t.value.num ≠ 0),t.ticks+2⟩

theorem test_spec {b A x y k l} (f : Form b A x k) (g : Form b A y l) :
    (test f g).value=decide (x≤y) ∧ (test f g).ticks ≤ budget b A (k+l+1)+2 := by
  obtain ⟨he,hc⟩ := eval_spec (node .flag f g)
  refine ⟨?_,Nat.add_le_add_right hc 2⟩
  change decide ((eval (node .flag f g)).value.num ≠ 0)=decide (x≤y)
  rw [he]
  by_cases h : x≤y <;> simp [gate,h]

/-- Charges all vector-to-list visits even when a representation is not shared. -/
def fetch {α : Type*} {k : ℕ} (v : Vector α k) (i : Fin k) : Work α :=
  let t := SlotKernels.fetch v.toList i.val
  have e : t.1=some (v.get i) := by
    rw [(SlotKernels.fetch_spec v.toList i.val).1]
    simp [Vector.get_eq_getElem,Vector.getElem?_eq_getElem i.isLt]
  ⟨t.1.get (by rw [e]; rfl),k+t.2+1⟩

theorem fetch_spec {α : Type*} {k : ℕ} (v : Vector α k) (i : Fin k) :
    (fetch v i).value=v.get i ∧ (fetch v i).ticks ≤ k+k+1 := by
  let t := SlotKernels.fetch v.toList i.val
  have e : t.1=some (v.get i) := by
    rw [(SlotKernels.fetch_spec v.toList i.val).1]
    simp [Vector.get_eq_getElem,Vector.getElem?_eq_getElem i.isLt]
  constructor
  · exact Option.some.inj ((Option.some_get _).trans e)
  · have h := (SlotKernels.fetch_spec v.toList i.val).2
    rw [Vector.length_toList] at h
    exact Nat.add_le_add_right (Nat.add_le_add_left h k) 1

/-- A caller supplies the bit cost of moving a visited record (inclusive of its address). -/
def leaf {b A} {q : ℚ} (r : Work ℚ) (he : r.value=q) (hq : Fits q b)
    (recordBits : ℕ) (hr : r.ticks*recordBits ≤ A) : Form b A q 1 :=
  ⟨.input r.value,r.ticks*recordBits,he,he.symm ▸ hq,Nat.le_refl _,by simpa using hr⟩

def vectorLeaf {k b A} (v : Vector ℚ k) (i : Fin k) (h : Fits (v.get i) b)
    (w : ℕ) (cap : (k+k+1)*w ≤ A) : Form b A (v.get i) 1 :=
  leaf (fetch v i) (fetch_spec v i).1 h w ((Nat.mul_le_mul_right w (fetch_spec v i).2).trans cap)

def matrixLeaf {m n b A} (v : Vector (Vector ℚ m) n) (j : Fin n) (i : Fin m)
    (h : Fits ((v.get j).get i) b) (w : ℕ) (cap : ((n+n+1)+(m+m+1))*w ≤ A) :
    Form b A ((v.get j).get i) 1 :=
  let row := fetch v j
  let col := fetch row.value i
  let read : Work ℚ := ⟨col.value,row.ticks+col.ticks⟩
  have e := (fetch_spec row.value i).1.trans (congrArg (fun s : Vector ℚ m ↦ s.get i) (fetch_spec v j).1)
  leaf read e h w ((Nat.mul_le_mul_right w (Nat.add_le_add (fetch_spec v j).2 (fetch_spec row.value i).2)).trans cap)

def total {I : Type*} {b A k} {q : I → ℚ} (f : ∀ i,Form b A (q i) k) :
    (xs : List I) → Form b A ((xs.map q).sum) (1+xs.length*(k+1))
  | [] => grow (constant 0 (zero_b b)) (by simp)
  | i::is => grow (node .add (f i) (total f is)) (by simp only [List.length_cons,Nat.succ_mul]; omega)

end UFL.OuterWord
