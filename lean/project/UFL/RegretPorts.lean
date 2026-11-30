import UFL.BitTapeStore
import UFL.RegretBinaryRun

/-! Value-returning table ports. The reference function appears in the
correctness statement, while the actual binary reader decodes the answer tape. -/
namespace UFL.RegretPorts
open UFL.BoundaryMeter UFL.WordStore UFL.BinaryWords UFL.ScoreBits

structure Source {I A : Type*} (ref : I → A) (price : ℕ) where
  get : I → Work A
  same : ∀ i,(get i).value=ref i
  limited : ∀ i,(get i).ticks ≤ price

def lookupCost (N W : ℕ) := (N*(3*N+3)+1)+(4*(N*(W+1))+2*W+1)

def wordSource {N W : ℕ} (f : Fin N → Word) (hf : ∀ i,(f i).length ≤ W) (s : Tape)
    (hs : s=wire (List.ofFn f)) : Source f (lookupCost N W) := by
  let atIndex := fun i : Fin N => runBinary [CachedReadTrace.address i] s
  have profile (i : Fin N) : (atIndex i).answers=[f i] ∧ (atIndex i).ticks ≤ lookupCost N W := by
    obtain ⟨ha,_,hc⟩ := CachedReadTrace.reads [i] f W hf
    simpa [atIndex,hs,lookupCost] using And.intro ha hc
  refine ⟨fun i => ⟨(atIndex i).answers.headD [],(atIndex i).ticks⟩,?_,fun i => (profile i).2⟩
  intro i
  change (atIndex i).answers.headD []=f i
  rw [(profile i).1]; rfl

def natSource (f : Fin N → ℕ) (w : ℕ) (hf : ∀ i,f i < 2^w) (s : Tape)
    (hs : s=wire (List.ofFn (fun i => encode w (f i)))) : Source f (lookupCost N w+4*(w+1)^2) := by
  let p := wordSource (fun i => encode w (f i)) (fun i => (CachedReadTrace.encoded_length w (f i)).le) s hs
  refine ⟨fun i => let q := p.get i; ⟨val q.value,q.ticks+4*(w+1)^2⟩,?_,fun i => Nat.add_le_add_right (p.limited i) _⟩
  intro i; change val (p.get i).value=f i
  rw [p.same i,encode_val _ _ (hf i)]

def ratSource (f : Fin N → ℚ) (b : ℕ) (hf : ∀ i,Fits (f i) b) (s : Tape)
    (hs : s=wire (List.ofFn (fun i => RationalStorage.encodeField (b+1) (f i)))) :
    Source f (lookupCost N (2*(b+1)+1)+8*(b+2)^2) := by
  let p := wordSource (fun i => RationalStorage.encodeField (b+1) (f i))
    (fun i => (RationalStorage.width _ _).le) s hs
  have field (i) : RationalStorage.decodeField (b+1) (p.get i).value=((f i).num,(f i).den) := by
    rw [p.same i]; exact RationalStorage.recover _ _ (RationalTreeCost.strict_fits (hf i))
  refine ⟨fun i => ⟨BitTapeStore.unpack b (p.get i).value (f i) (field i),(p.get i).ticks+8*(b+2)^2⟩,
    fun i => BitTapeStore.unpack_value b (p.get i).value (f i) (field i),fun i => Nat.add_le_add_right (p.limited i) _⟩

def finSource (f : Fin N → Fin M) (w : ℕ) (hf : ∀ i,(f i).val < 2^w) (s : Tape)
    (hs : s=wire (List.ofFn (fun i => encode w (f i).val))) :
    Source f (lookupCost N w+4*(w+1)^2) := by
  let p := natSource (fun i => (f i).val) w hf s hs
  refine ⟨fun i => ⟨⟨(p.get i).value,by rw [p.same i]; exact (f i).isLt⟩,(p.get i).ticks⟩,
    fun i => Fin.ext (p.same i),p.limited⟩

def reindex {I J A : Type*} (ix : I → J) (f : J → A) (p : Source f H) :
    Source (fun i => f (ix i)) H :=
  ⟨fun i => p.get (ix i),fun i => p.same (ix i),fun i => p.limited (ix i)⟩

def bound {I A : Type*} {f : I → A} (p : Source f H) (h : H ≤ K) : Source f K :=
  ⟨p.get,p.same,fun i => (p.limited i).trans h⟩

/-- Emits every actual slot, in order, using a delimiter and three
elementary transfers for each data bit (read, tag, write). -/
def prependWord : Word → Tape → Work Tape
  | [],s => ⟨Cell.stop::s,1⟩
  | b::bs,s => let r := prependWord bs s; ⟨Cell.bit b::r.value,r.ticks+3⟩

theorem prependWord_spec (w : Word) (s : Tape) :
    (prependWord w s).value=prepend w s ∧ (prependWord w s).ticks=3*w.length+1 := by
  induction w with
  | nil => simp [prependWord,prepend]
  | cons b bs ih =>
    constructor
    · change Cell.bit b::(prependWord bs s).value=_
      rw [ih.1]; rfl
    · change (prependWord bs s).ticks+3=3*(bs.length+1)+1
      rw [ih.2]; ring

def writeList {I : Type*} (word : I → Work Word) : List I → Work Tape
  | [] => ⟨[],0⟩
  | i::is =>
    let q := word i
    let r := writeList word is
    let p := prependWord q.value r.value
    ⟨p.value,q.ticks+r.ticks+p.ticks+1⟩

theorem writeList_spec {I : Type*} (word : I → Work Word) (f : I → Word) (C W : ℕ)
    (same : ∀ i,(word i).value=f i) (cost : ∀ i,(word i).ticks ≤ C) (width : ∀ i,(f i).length ≤ W)
    (xs : List I) :
    (writeList word xs).value=wire (xs.map f) ∧ (writeList word xs).ticks ≤ xs.length*(C+3*W+2) := by
  induction xs with
  | nil => simp [writeList,wire]
  | cons i xs ih =>
    obtain ⟨he,ht⟩ := prependWord_spec (word i).value (writeList word xs).value
    constructor
    · change (prependWord _ _).value=_; rw [he,same i,ih.1]; rfl
    · change (word i).ticks+(writeList word xs).ticks+(prependWord _ _).ticks+1 ≤ _
      rw [ht,same i,List.length_cons,Nat.add_mul,Nat.one_mul]
      have h := width i; have c := cost i; have r := ih.2; omega

end UFL.RegretPorts
