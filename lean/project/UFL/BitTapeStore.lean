import UFL.TapeReads
import UFL.RationalStorage
import UFL.BinaryChooser

/-! An actual writable, binary-addressed tape for an adaptive residual vector.
    Array values used by subsequent scores can be reconstructed from the answer
    words; the reference vector occurs only in correctness proofs. -/
namespace UFL.BitTapeStore
open UFL.WordStore UFL.RationalStorage UFL.BinaryWords UFL.ArrayChooser UFL.ScoreBits UFL.BinaryChooser

def charge (N b : ℕ) := N*(3*N+3)+1+(4*(N*(2*(b+1)+1+1))+2*(2*(b+1)+1)+1)

def repr (v : _root_.Vector ℚ N) (b : ℕ) := List.ofFn (fun i ↦ encodeField (b+1) (read v i))

structure Stored (v : _root_.Vector ℚ N) (b : ℕ) where
  tape : Tape
  correct : tape=wire (repr v b)

def boot (v : _root_.Vector ℚ N) (b : ℕ) : Stored v b := ⟨wire (repr v b),rfl⟩

def put (i : Fin N) (new : Word) : BinaryRequest := ⟨encode N i.val,some new⟩

private theorem cursor (i : Fin N) : (decodeCursor (encode N i.val)).1=List.replicate i.val () := by
  have h := cursor_eq (decodeCursor (encode N i.val)).1
  rw [decode_length,encode_val _ _ (i.isLt.trans_le (Nat.le_of_lt Nat.lt_two_pow_self))] at h
  exact h

private theorem words_set (v : _root_.Vector ℚ N) (b : ℕ) (i : Fin N) (a : ℚ) :
    (repr v b).set i.val (encodeField (b+1) a)=repr (v.set i.val a) b := by
  apply List.ext_getElem
  · simp [repr]
  · intro k hk hl
    have hkn : k < N := by simpa [repr] using hl
    let r : Fin N := ⟨k,hkn⟩
    by_cases he : i=r
    · subst i; simp [repr,ArrayChooser.read,r]
    · have ne : i.val ≠ k := fun e ↦ he (Fin.ext e)
      simp [repr,ArrayChooser.read,List.getElem_set,Vector.getElem_set,ne,Ne.symm ne]

theorem put_spec (v : _root_.Vector ℚ N) (b : ℕ) (s : Stored v b) (i : Fin N) (a : ℚ) :
    let o := runBinary [put i (encodeField (b+1) a)] s.tape
    o.answers=[encodeField (b+1) (read v i)] ∧ o.finalTape=wire (repr (v.set i.val a) b) ∧
      o.ticks ≤ charge N b := by
  let xs := repr v b
  let nw := encodeField (b+1) a
  let ow := encodeField (b+1) (read v i)
  let pre := xs.take i.val
  let aft := xs.drop (i.val+1)
  have hn : xs.length=N := List.length_ofFn
  have hi : i.val < xs.length := by rw [hn]; exact i.isLt
  have ho : xs[i.val]=ow := by simp [xs,repr,ow]
  have hform : pre++ow::aft=xs := by dsimp only [pre,aft]; rw [←ho,List.getElem_cons_drop,List.take_append_drop]
  have plen : pre.length=i.val := by simp [pre,Nat.min_eq_left hi.le]
  have hnew : pre++nw::aft=repr (v.set i.val a) b := by
    rw [←words_set]; change pre++nw::aft=xs.set i.val nw
    rw [List.set_eq_take_append_cons_drop,if_pos hi]
  have hacc := access_at pre ow aft (some nw)
  simp only [plen,hform,Option.getD_some,hnew] at hacc
  let q := put i nw
  have ha : q.address.length ≤ N ∧ val q.address < N := by
    exact ⟨(CachedReadTrace.encoded_length _ _).le,(encode_val _ _ (i.isLt.trans_le (Nat.le_of_lt Nat.lt_two_pow_self))).trans_lt i.isLt⟩
  have h := binary_execution_bound N (2*(b+1)+1) N [q] xs hn
    (fun w hw ↦ by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw; exact (RationalStorage.width _ _).le)
    (by intro r hr; simp only [List.mem_singleton] at hr; subst r; exact ha)
    (by intro r hr w hw; simp only [List.mem_singleton] at hr; subst r; simp [q,put] at hw; subst w; exact (RationalStorage.width _ _).le)
  refine ⟨?_,?_,by obtain ⟨_,_,_,_,_,hh⟩ := h; simpa only [s.correct,List.length_singleton,Nat.one_mul,charge,xs,q,nw] using hh⟩
  · simp only [s.correct,runBinary,prepareRequests,execute,put,cursor,hacc,xs,nw,ow]
  · simp only [s.correct,runBinary,prepareRequests,execute,put,cursor,hacc,xs,nw]

def unpack (b : ℕ) (word : Word) (q : ℚ) (h : decodeField (b+1) word=(q.num,q.den)) : ℚ :=
  let raw := decodeField (b+1) word
  let f : RationalWork.Fields := ⟨raw.1,raw.2,0⟩
  f.pack ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem unpack_value (b : ℕ) (w : Word) (q : ℚ) (h : decodeField (b+1) w=(q.num,q.den)) : unpack b w q h=q :=
  RationalWork.Fields.pack_eq _ ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

structure Wrote (v : _root_.Vector ℚ N) (b : ℕ) (i : Fin N) (a : ℚ) where
  stored : Stored (v.set i.val a) b
  old : ℚ
  ticks : ℕ
  correct : old=read v i
  limited : ticks ≤ charge N b

def write (v : Bits N b) (s : Stored v.array b) (i : Fin N) (a : ℚ) : Wrote v.array b i a :=
  let o := runBinary [put i (encodeField (b+1) a)] s.tape
  let hh := put_spec v.array b s i a
  let old := o.answers.headD []
  have hd : decodeField (b+1) old=((read v.array i).num,(read v.array i).den) := by
    change decodeField (b+1) (o.answers.headD [])=_
    rw [hh.1]; exact recover _ _ (RationalTreeCost.strict_fits (v.bounded i))
  ⟨⟨o.finalTape,hh.2.1⟩,unpack b old (read v.array i) hd,o.ticks,unpack_value ..,hh.2.2⟩

structure Scan (v : _root_.Vector ℚ N) (b : ℕ) where
  bits : Bits N b
  ticks : ℕ
  correct : bits.array=v
  limited : ticks ≤ N*charge N b

@[noinline] def reread (v : Bits N b) (s : Stored v.array b) : Scan v.array b := by
  let f := fun i ↦ encodeField (b+1) (read v.array i)
  let o := runBinary ((List.finRange N).map CachedReadTrace.address) s.tape
  have hs := CachedReadTrace.reads (List.finRange N) f (2*(b+1)+1) (fun i ↦ (RationalStorage.width _ _).le)
  have ans : o.answers=List.ofFn f := by
    dsimp only [o]; rw [s.correct]; exact hs.1.trans List.ofFn_eq_map.symm
  let words := o.answers.toArray
  have len : words.size=N := by simp [words,ans]
  let atWord (i : Fin N) := words[i.val]'(by rw [len]; exact i.isLt)
  have hread (i : Fin N) : decodeField (b+1) (atWord i)=((read v.array i).num,(read v.array i).den) := by
    simp only [atWord,words,List.getElem_toArray,ans,List.getElem_ofFn,f]
    exact recover _ _ (RationalTreeCost.strict_fits (v.bounded i))
  let out := _root_.Vector.ofFn (fun i ↦ unpack b (atWord i) (read v.array i) (hread i))
  have he : out=v.array := by
    ext i h
    simp [out,unpack_value,ArrayChooser.read]
  exact ⟨⟨out,he ▸ v.bounded⟩,o.ticks,he,by dsimp only [o]; rw [s.correct]; simpa only [List.length_finRange,charge,repr,f] using hs.2.2⟩

end UFL.BitTapeStore
