import UFL.RunCache
import UFL.RunCounts
import UFL.SlotKernels
import UFL.BoundaryMeter

/-! Extract a bounded slot list directly from the finite-set representation.
    The representative can have any order: enumerate the finite original
    identifiers, retaining exactly those found by an actual list probe. -/
namespace UFL.CentralReadout
open UFL.RationalRun UFL.RunCache UFL.SlotKernels UFL.BoundaryMeter

def identifiers (m D : ℕ) : List (Slot m D) :=
  (List.finRange (m*D)).map finProdFinEquiv.symm

theorem all_ids (x : Slot m D) : x ∈ identifiers m D := by
  exact List.mem_map.mpr ⟨finProdFinEquiv x,List.mem_finRange _,finProdFinEquiv.symm_apply_apply x⟩

theorem ids_nodup (m D : ℕ) : (identifiers m D).Nodup :=
  (List.nodup_finRange _).map finProdFinEquiv.symm.injective

def scan [DecidableEq α] (rep : List α) : List α → Work (List α)
  | [] => ⟨[],1⟩
  | x::xs =>
    let q := probe x rep
    let r := scan rep xs
    ⟨if q.1 then x::r.value else r.value,q.2+r.ticks+2⟩

theorem scan_spec [DecidableEq α] (rep pool : List α) :
    (scan rep pool).value=pool.filter (fun x ↦ decide (x∈rep)) ∧
    (scan rep pool).ticks ≤ pool.length*(rep.length+2)+1 := by
  induction pool with
  | nil => exact ⟨rfl,by simp [scan]⟩
  | cons x xs ih =>
    have h := probe_spec x rep
    refine ⟨by simp only [scan,h.1,ih.1,List.filter_cons],?_⟩
    change (probe x rep).2+(scan rep xs).ticks+2 ≤ (xs.length+1)*(rep.length+2)+1
    rw [Nat.succ_mul]; omega

@[noinline] def words (s : Multiset (Slot m D)) : List (Slot m D) :=
  Quotient.liftOn s (fun rep ↦ (scan rep (identifiers m D)).value) (by
    intro a b perm
    rw [(scan_spec _ _).1,(scan_spec _ _).1]
    apply congrArg (fun test ↦ (identifiers m D).filter test)
    funext x
    exact decide_eq_decide.mpr (List.Perm.mem_iff perm))

theorem words_spec (s : Multiset (Slot m D)) :
    (words s).Nodup ∧ (∀ x, x∈words s ↔ x∈s) ∧ (words s).length ≤ m*D := by
  induction s using Quotient.inductionOn with
  | _ rep =>
    change (scan rep (identifiers m D)).value.Nodup ∧
      (∀ x, x ∈ (scan rep (identifiers m D)).value ↔ x∈rep) ∧ (scan rep (identifiers m D)).value.length ≤ m*D 
    have eq := (scan_spec rep (identifiers m D)).1
    rw [eq]
    exact ⟨(ids_nodup m D).filter _,fun x ↦ by simp [all_ids],by
      apply (List.length_filter_le _ _).trans
      simp [identifiers]⟩

def limit (m D : ℕ) := (m*D)*(m*D+2)+1

@[noinline] def extractCols (v : Frozen m J D) : Work (List (Slot m D)) :=
  ⟨words v.active.val,limit m D⟩

theorem extractCols_spec (v : Frozen m J D) :
    (extractCols v).value.Nodup ∧ (∀ x, x∈(extractCols v).value ↔ x∈v.active) ∧
    (extractCols v).value.length ≤ m*D ∧ (extractCols v).ticks ≤ limit m D :=
  let s := words_spec v.active.val
  ⟨s.1,s.2.1,s.2.2,le_rfl⟩

theorem physical (v : Frozen m J D) (rep : List (Slot m D)) (hr : (rep:Multiset _)=v.active.val) :
    (scan rep (identifiers m D)).value=(extractCols v).value ∧ (scan rep (identifiers m D)).ticks ≤ (extractCols v).ticks := by
  have eq : rep.length=v.active.card := by simpa using congrArg Multiset.card hr
  have cap : rep.length ≤ m*D := eq.trans_le (RunCounts.active_cap v.view)
  have he : words (rep:Multiset (Slot m D))=(scan rep (identifiers m D)).value := rfl
  rw [hr] at he
  refine ⟨he.symm,?_⟩
  have h := (scan_spec rep (identifiers m D)).2
  simp only [identifiers,List.length_map,List.length_finRange] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right cap 2)) 1)

end UFL.CentralReadout
