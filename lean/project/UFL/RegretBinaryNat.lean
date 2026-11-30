import UFL.BinaryProduct
import UFL.BoundaryMeter
import UFL.RegretWork

namespace UFL.RegretBinaryNat
open UFL.BinaryWords UFL.BoundaryMeter UFL.Regret

def overhead (w : ℕ) := 8*(w+1)^2

def add (w a b : ℕ) : Work ℕ :=
  let x := BinaryProduct.plus w (encode w a) (encode w b)
  ⟨val x.out,x.cells+overhead w⟩

theorem add_spec (w a b : ℕ) (h : a+b < 2^w) :
    (add w a b).value=a+b ∧ (add w a b).ticks=3*w+overhead w := by
  have ha : a < 2^w := by omega
  have hb : b < 2^w := by omega
  have H := BinaryProduct.addition w (encode w a) (encode w b)
    (BinaryWork.encode_length _ _).le (BinaryWork.encode_length _ _).le
    (by rw [encode_val _ _ ha,encode_val _ _ hb]; exact h)
  exact ⟨by simpa only [add,encode_val _ _ ha,encode_val _ _ hb] using H.1,
    congrArg (·+overhead w) H.2.2⟩

def sub (w a b : ℕ) : Work ℕ :=
  let v := BinaryWords.sub w (encode w a) (encode w b) false
  ⟨if v.carry then 0 else val v.out,v.cells+overhead w⟩

theorem sub_spec (w a b : ℕ) (ha : a < 2^w) (hb : b < 2^w) :
    (sub w a b).value=a-b ∧ (sub w a b).ticks=w+overhead w := by
  let z := BinaryWords.sub w (encode w a) (encode w b) false
  obtain ⟨hm,hv,hc⟩ := subtract_or_keep w (encode w a) (encode w b)
    (BinaryWork.encode_length _ _).le (BinaryWork.encode_length _ _).le
  rw [encode_val _ _ ha,encode_val _ _ hb] at hm hv
  change (z.carry=true ↔ a < b) at hm
  change (z.carry=false → val z.out=a-b) at hv
  change (if z.carry then 0 else val z.out)=a-b ∧ z.cells+overhead w=w+overhead w
  refine ⟨?_,congrArg (·+overhead w) hc⟩
  cases hz : z.carry
  · simpa only [Bool.false_eq_true,ite_false] using hv hz
  · simp only [ite_true]; have := hm.mp hz; omega

def width (t : ℕ) := t+3
theorem room (t : ℕ) : t+1 < 2^(width t) := by
  have hh := Nat.lt_two_pow_self (n:=t+2)
  dsimp [width]; rw [show t+3=(t+2)+1 by omega,pow_succ]; omega

def cell (w weight assigned delta opened : ℕ) : Work (ℕ × ℕ) :=
  let a := add w weight delta
  let b := sub w a.value opened
  let c := add w assigned delta
  ⟨(b.value,c.value),a.ticks+b.ticks+c.ticks⟩

def cellBound (w : ℕ) := (3*w+overhead w)+(w+overhead w)+(3*w+overhead w)

theorem cell_spec (w weight assigned delta opened : ℕ) (hw : weight+delta < 2^w)
    (ha : assigned+delta < 2^w) (ho : opened < 2^w) :
    (cell w weight assigned delta opened).value=(weight+delta-opened,assigned+delta) ∧
    (cell w weight assigned delta opened).ticks=cellBound w := by
  obtain ⟨e₁,c₁⟩ := add_spec w weight delta hw
  obtain ⟨e₃,c₃⟩ := add_spec w assigned delta ha
  obtain ⟨e₂,c₂⟩ := sub_spec w (weight+delta) opened hw ho
  simp only [cell,cellBound,e₁,e₂,e₃,c₁,c₂,c₃,and_self]

def updateBound (m n w : ℕ) := n*(m*cellBound w)+m*(3*w+overhead w)

private theorem vectorGet {A : Type*} {k : ℕ} (f : Fin k → A) (i : Fin k) : (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]=f i
  simp

def advance {m n : ℕ} (w : ℕ) (s : Counts m n) (v : Move m n) : Work (Counts m n) :=
  let cells := matrixStore (fun j i => cell w (s.weight j i) (s.assigned j i) (bit v.dest j i) (v.y i))
  let cols := Vector.ofFn (fun i => add w (s.opened i) (v.y i))
  let c := countView (matrixStore (fun j i => ((cells.get j).get i).value.1))
    (matrixStore (fun j i => ((cells.get j).get i).value.2)) (fun i => (cols.get i).value)
  ⟨c,(∑ j,∑ i,((cells.get j).get i).ticks)+∑ i,(cols.get i).ticks⟩

theorem advance_spec {m n : ℕ} (T : ℕ) (s : Counts m n) (v : Move m n)
    (hw : ∀ j i,s.weight j i ≤ T) (hx : ∀ j i,s.assigned j i ≤ T)
    (ho : ∀ i,s.opened i ≤ T) (hy : ∀ i,v.y i ≤ 1) :
    (advance (width T) s v).value=update s v ∧ (advance (width T) s v).ticks=updateBound m n (width T) := by
  let w := width T
  have hroom : T+1 < 2^w := room T
  have hcell (j : Fin n) (i : Fin m) := cell_spec w (s.weight j i) (s.assigned j i) (bit v.dest j i) (v.y i)
    ((Nat.add_le_add (hw j i) (bit_le _ _ _)).trans_lt hroom)
    ((Nat.add_le_add (hx j i) (bit_le _ _ _)).trans_lt hroom) ((hy i).trans_lt (by omega))
  have hcol (i : Fin m) := add_spec w (s.opened i) (v.y i) ((Nat.add_le_add (ho i) (hy i)).trans_lt hroom)
  change (advance w s v).value=update s v ∧ (advance w s v).ticks=updateBound m n w
  constructor
  · apply counts_ext <;> intros <;> simp only [advance,countView,update,cache_apply,matrixStore_get,vectorGet,
      fun j i => (hcell j i).1,fun i => (hcol i).1]
  · simp only [advance,updateBound,matrixStore_get,vectorGet,fun j i => (hcell j i).2,fun i => (hcol i).2,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

end UFL.RegretBinaryNat
