import UFL.TapedChooser
import UFL.CentralMembership
import UFL.CentralColumns

/-! The core numerical and comparison ledgers share the same realized
    transition. Additional charges refer to specific indexed-vector writes,
    score leaf reads, membership probes, and column materializations. -/
namespace UFL.CentralAudit
open UFL.RunCache UFL.RationalRun UFL.BinaryRounding UFL.Controller

def supplement (M J u : ℕ) :=
  TapedChooser.tapeFee M J u+CentralMembership.bound M J+CentralColumns.bound M

def stageVisitsAll (M J Δ u V : ℕ) := V+stageVisits M J Δ+supplement M J u

/-- Charge the two structural tariffs once. Their concrete dynamic work is
    bounded below in `covers_reads`; the selection tournament is run once. -/
def audited (t : State m J Δ) (ideal : Data t.active.card J)
    (u B V : ℕ) (feed : Supplied ideal u B V) :
    Receipt (advanceWith t ideal ideal.choose) (B+stageBits (m*Δ) J u) (stageVisitsAll (m*Δ) J Δ u V) := by
  let N := t.active.card
  let M := m*Δ
  let hm : N ≤ M := RunCounts.active_cap t
  let selected := TapedChooser.advance t ideal u B V feed
  have hmemb : CentralMembership.bound N J ≤ CentralMembership.bound M J := by unfold CentralMembership.bound; gcongr
  have hg : CentralColumns.bound N ≤ CentralColumns.bound M := Nat.mul_le_mul hm (Nat.mul_le_mul hm (CentralColumns.mono hm))
  have h := Nat.add_le_add (Nat.add_le_add selected.visits_le hmemb) hg
  exact ⟨selected.current,selected.binary,selected.visits+CentralMembership.bound N J+CentralColumns.bound N,
    selected.same,selected.binary_le,by simpa only [stageVisitsAll,supplement,Nat.add_assoc] using h⟩

theorem covers_reads (t : State m J Δ) (ideal : Data t.active.card J) (D : Fin m → Fin m → ℚ)
    (g P : ℚ) (u B V : ℕ) (feed : Supplied ideal u B V) :
    let h := RunCounts.active_cap t
    let out := audited t ideal u B V feed
    let actual := TapedChooser.advance t ideal u B V feed
    actual.visits+CentralMembership.work feed.data u (m*Δ) feed.size h+CentralColumns.work t D g P u ≤ out.visits := by
  have hm := CentralMembership.total feed.data u (m*Δ) feed.size (RunCounts.active_cap t)
  have hc := CentralColumns.tight_total t D g P u
  exact Nat.add_le_add (Nat.add_le_add_left hm _) hc

def forward (D : Fin m → Fin m → ℚ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n T u B V : ℕ) (init : State m J Δ)
    (supply : (r : ℕ) → r < T → (t : State m J Δ) → t=loop D d w R g s n T init r →
      Supplied (cachedData t D d w R g s n r T) u B V) :
    (fuel r : ℕ) → r+fuel ≤ T → Receipt (loop D d w R g s n T init r)
      (r*(B+stageBits (m*Δ) J u)) (r*(stageVisitsAll (m*Δ) J Δ u V)) → Receipt (loop D d w R g s n T init (r+fuel))
      ((r+fuel)*(B+stageBits (m*Δ) J u)) ((r+fuel)*(stageVisitsAll (m*Δ) J Δ u V))
  | 0,_,_,prev => prev
  | k+1,r,hr,prev =>
    let t := prev.current.view
    let ref := cachedData t D d w R g s n r T
    let next := audited t ref u B V (supply r (by omega) t prev.same)
    let after : Receipt (loop D d w R g s n T init (r+1)) ((r+1)*(B+stageBits (m*Δ) J u))
      ((r+1)*(stageVisitsAll (m*Δ) J Δ u V)) := ⟨next.current,prev.binary+next.binary,prev.visits+next.visits,
     next.same.trans (congrArg (fun st ↦ let p := cachedData st D d w R g s n r T; advanceWith st p p.choose) prev.same),
     by simpa [Nat.add_mul] using Nat.add_le_add prev.binary_le next.binary_le,
     by simpa [Nat.add_mul] using Nat.add_le_add prev.visits_le next.visits_le⟩
    have result := forward D d w R g s n T u B V init supply k (r+1) (by omega) after
    by simpa only [Nat.succ_add,Nat.add_succ] using result

def run (D : Fin m → Fin m → ℚ) (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n T u B V : ℕ) (init : State m J Δ)
    (supply : (r : ℕ) → r < T → (t : State m J Δ) → t=loop D d w R g s n T init r →
      Supplied (cachedData t D d w R g s n r T) u B V) (r : ℕ) (hr : r ≤ T) :
    Receipt (loop D d w R g s n T init r) (r*(B+stageBits (m*Δ) J u)) (r*(stageVisitsAll (m*Δ) J Δ u V)) := by
  let seed : Receipt (loop D d w R g s n T init 0) (0*(B+stageBits (m*Δ) J u)) (0*(stageVisitsAll (m*Δ) J Δ u V)) :=
    ⟨freeze init,0,0,view_freeze _,Nat.zero_le _,Nat.zero_le _⟩
  simpa only [Nat.zero_add] using forward D d w R g s n T u B V init supply r 0 (by omega) seed

theorem end_state (d : Fin J → Fin m → ℚ) (w : Fin m → ℚ) (R : Fin J → ℚ)
    (g s : ℚ) (n T u B V : ℕ) (init : State m J Δ)
    (supply : (r : ℕ) → r < T → (t : State m J Δ) → t=loop (pairTable d) d w R g s n T init r →
      Supplied (cachedData t (pairTable d) d w R g s n r T) u B V) (r : ℕ) (hr : r ≤ T) :
    let out := run (pairTable d) d w R g s n T u B V init supply r hr
    out.current.view=runCached d w R g s n T init r ∧
      out.binary ≤ r*(B+stageBits (m*Δ) J u) ∧
      out.visits ≤ r*stageVisitsAll (m*Δ) J Δ u V :=
  ⟨(run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).same.trans (frozen_eq _ _ _ _ _ _ _ _ _ _).symm,
   (run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).binary_le,(run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).visits_le⟩

end UFL.CentralAudit
