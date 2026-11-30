import UFL.ControllerReachable
import UFL.OuterAssembly
import UFL.OuterPrice

/-! The width, number of fields, and binary address lengths of the physical
    controller table all fit the storage price used by the enclosing program. -/
namespace UFL.ControllerPrice
open UFL.Controller UFL.ControllerFields UFL.ControllerTape UFL.OuterAssembly

theorem slots_le_layout (m n D b N : ℕ) (h : N ≤ m*D) :
    slots N n ≤ layoutPrice m n D b := by
  let A := layoutSlots m n D
  let W := layoutField m n D b
  have ha : N+n+4 ≤ A+1 := by dsimp only [A,layoutSlots]; omega
  have hs : slots N n ≤ (N+n+4)^2 := by unfold slots; ring_nf; omega
  apply (hs.trans (Nat.pow_le_pow_left ha 2)).trans
  change (A+1)^2 ≤ (A+1)^2*((W*(3*A+3)+1)+(4*(A*(W+1))+2*W+1)+W+1)
  exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)

theorem batch (p : Data N n) (m D b u H C V : ℕ) (hp : RunHeights.Bounded p u) (hN : N ≤ m*D)
    (hu : u ≤ H) (ks : List (Key N n))
    (count : ks.length ≤ (OuterPrice.capacity (layoutPrice m n D b) C V H)^2) :
    let K := OuterPrice.capacity (layoutPrice m n D b) C V H
    let out := ControllerTape.read p u ks
    out.answers.map (RationalStorage.decodeField (u+1)) =
      ks.map (fun k ↦ ((field p k).num,(field p k).den)) ∧ out.ticks ≤ OuterPrice.storePrice K := by
  let K := OuterPrice.capacity (layoutPrice m n D b) C V H
  let M := slots N n
  let W := 2*(u+1)+1
  have hm : M ≤ K := (slots_le_layout m n D b N hN).trans (OuterPrice.layout_le ..)
  have hw : W ≤ K := (show W ≤ 4*(H+2) by dsimp [W]; omega).trans (OuterPrice.height_le ..)
  obtain ⟨answers,_,hc⟩ := read_many p u hp ks
  refine ⟨answers,hc.trans ?_⟩
  change ks.length*(M*(3*M+3)+1+(4*(M*(W+1))+2*W+1)) ≤ OuterPrice.storePrice K
  calc
    _ ≤ K^2*(K*(3*K+3)+1+(4*(K*(K+1))+2*K+1)) := by gcongr
    _ ≤ _ := by unfold OuterPrice.storePrice; ring_nf; omega

#print axioms batch
end UFL.ControllerPrice
