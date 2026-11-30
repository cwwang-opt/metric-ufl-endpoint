import UFL.RegretPorts

namespace UFL.RegretPortBank
open UFL.RegretPorts UFL.BoundaryMeter UFL.WordStore UFL.BinaryWords

structure Stored {I A : Type*} (f : I → A) (Q W : ℕ) where
  source : Source f Q
  writes : ℕ
  limited : writes ≤ W

def natRead (N w : ℕ) := lookupCost N w+4*(w+1)^2
def natWrite (N w : ℕ) := N*((1+4*(w+1)^2)+3*w+2)+N

def natBank (f : Fin N → ℕ) (w : ℕ) (hf : ∀ i,f i < 2^w) : Stored f (natRead N w) (natWrite N w) := by
  let word := fun i : Fin N => (⟨encode w (f i),1+4*(w+1)^2⟩ : Work Word)
  let out := writeList word (List.finRange N)
  obtain ⟨hs,hb⟩ := writeList_spec word (fun i => encode w (f i)) (1+4*(w+1)^2) w
    (fun _ => rfl) (fun _ => le_rfl) (fun i => (CachedReadTrace.encoded_length w (f i)).le) (List.finRange N)
  have same : out.value=wire (List.ofFn (fun i => encode w (f i))) := by
    simpa only [List.ofFn_eq_map] using hs
  exact ⟨natSource f w hf out.value same,out.ticks+N,Nat.add_le_add_right (by simpa using hb) N⟩

def finBank (f : Fin N → Fin M) (w : ℕ) (hf : ∀ i,(f i).val < 2^w) : Stored f (natRead N w) (natWrite N w) := by
  let bank := natBank (fun i => (f i).val) w hf
  let p := bank.source
  let q : Source f (natRead N w) := ⟨fun i => ⟨⟨(p.get i).value,by rw [p.same i]; exact (f i).isLt⟩,(p.get i).ticks⟩,
    fun i => Fin.ext (p.same i),p.limited⟩
  exact ⟨q,bank.writes,bank.limited⟩

def ratRead (N b : ℕ) := lookupCost N (2*(b+1)+1)+8*(b+2)^2
def ratWrite (N b : ℕ) := N*((1+8*(b+2)^2)+3*(2*(b+1)+1)+2)+N

def ratBank (f : Fin N → ℚ) (b : ℕ) (hf : ∀ i,ScoreBits.Fits (f i) b) :
    Stored f (ratRead N b) (ratWrite N b) := by
  let word := fun i : Fin N => (⟨RationalStorage.encodeField (b+1) (f i),1+8*(b+2)^2⟩ : Work Word)
  let out := writeList word (List.finRange N)
  obtain ⟨hs,hb⟩ := writeList_spec word (fun i => RationalStorage.encodeField (b+1) (f i)) (1+8*(b+2)^2) _
    (fun _ => rfl) (fun _ => le_rfl) (fun i => (RationalStorage.width _ _).le) (List.finRange N)
  have same : out.value=wire (List.ofFn (fun i => RationalStorage.encodeField (b+1) (f i))) := by
    simpa only [List.ofFn_eq_map] using hs
  exact ⟨ratSource f b hf out.value same,out.ticks+N,Nat.add_le_add_right (by simpa using hb) N⟩

def indexFee (n m : ℕ) := 8*(n*m+n+m+2)^2

def productBank {A : Type*} (f : Fin n × Fin m → A) {Q W : ℕ}
    (v : Stored (fun i : Fin (n*m) => f (finProdFinEquiv.symm i)) Q W) :
    Stored f (Q+indexFee n m) (W+n*m*indexFee n m) := by
  refine ⟨⟨fun a => let z := v.source.get (finProdFinEquiv a); ⟨z.value,z.ticks+indexFee n m⟩,?_,
    fun a => Nat.add_le_add_right (v.source.limited (finProdFinEquiv a)) _⟩,
    v.writes+n*m*indexFee n m,Nat.add_le_add_right v.limited _⟩
  intro a
  change (v.source.get (finProdFinEquiv a)).value=f a
  simpa using v.source.same (finProdFinEquiv a)

def gridNat (f : Fin n × Fin m → ℕ) (w : ℕ) (hf : ∀ a,f a < 2^w) :
    Stored f (natRead (n*m) w+indexFee n m) (natWrite (n*m) w+n*m*indexFee n m) :=
  productBank f (natBank (fun i => f (finProdFinEquiv.symm i)) w (fun i => hf _))

def gridRat (f : Fin n × Fin m → ℚ) (b : ℕ) (hf : ∀ a,ScoreBits.Fits (f a) b) :
    Stored f (ratRead (n*m) b+indexFee n m) (ratWrite (n*m) b+n*m*indexFee n m) :=
  productBank f (ratBank (fun i => f (finProdFinEquiv.symm i)) b (fun i => hf _))

end UFL.RegretPortBank
