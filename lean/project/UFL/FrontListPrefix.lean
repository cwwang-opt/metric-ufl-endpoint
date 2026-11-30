import UFL.BinaryFrontScan

/-! The finite nearest-copy selector on a concrete list. No sort is needed:
the injective identity key makes the least element independent of list order. -/
namespace UFL.FrontListPrefix
open UFL.BoundaryMeter UFL.ScoreBits
variable {I : Type*} [DecidableEq I]

def cmpCost (b : ℕ) := 1+(RationalWork.allowance (b+1)+1+2)

def choose (b : ℕ) (f : I → ℚ) (hf : ∀ i,Fits (f i) b) (idx : I → ℕ) (a : I) (xs : List I) : Work I :=
  BinaryFrontScan.scan (fun _ => ⟨true,1⟩)
    (fun i j => let t := BinaryFrontScan.pair b (f i) (f j) (idx i) (idx j) (hf i) (hf j)
                ⟨t.value,t.ticks+2⟩) xs a

theorem choose_spec (b : ℕ) (f : I → ℚ) (hf : ∀ i,Fits (f i) b) (idx : I → ℕ)
    (hi : Function.Injective idx) (a : I) (xs : List I) :
    (choose b f hf idx a xs).value=ExecSelect.argmin f idx hi (a::xs).toFinset ⟨a,by simp⟩ ∧
    (choose b f hf idx a xs).ticks ≤ xs.length*cmpCost b := by
  let rank := ExecSelect.key f idx
  let cmp := fun i j => let t := BinaryFrontScan.pair b (f i) (f j) (idx i) (idx j) (hf i) (hf j)
                        (⟨t.value,t.ticks+2⟩ : Work Bool)
  have cs (i j) : (cmp i j).value=decide (rank i < rank j) ∧
      (cmp i j).ticks ≤ RationalWork.allowance (b+1)+1+2 := by
    obtain ⟨he,hc⟩ := BinaryFrontScan.pair_spec b (f i) (f j) (idx i) (idx j) (hf i) (hf j)
    exact ⟨he,Nat.add_le_add_right hc 2⟩
  obtain ⟨he,hc⟩ := BinaryFrontScan.scan_spec rank (fun _ => true) (fun _ => ⟨true,1⟩) cmp 1 _
    (fun _ => ⟨rfl,le_rfl⟩) cs xs a
  have hq := he.trans (BinaryFrontScan.all_least rank xs a)
  let z := (BoundaryRanks.least rank a xs).value
  let A := (a::xs).toFinset
  have hn : A.Nonempty := ⟨a,by simp [A]⟩
  let v := ExecSelect.argmin f idx hi A hn
  obtain ⟨hz,ha,hmin⟩ := BoundaryRanks.least_spec rank xs a
  change (z=a ∨ z∈xs) at hz
  have zin : z∈A := by simpa [A] using hz
  obtain ⟨hv,lower⟩ := ExecSelect.select_spec A hn rank (ExecSelect.key_injective f idx hi)
  change v ∈ A at hv
  change ∀ i ∈ A,rank v ≤ rank i at lower
  have upper : rank z ≤ rank v := by
    rcases (show v=a ∨ v∈xs by simpa [A] using hv) with h|h
    · rw [h]; exact ha
    · exact hmin v h
  exact ⟨hq.trans (ExecSelect.key_injective f idx hi (le_antisymm upper (lower z zin))),hc⟩

def without (a : I) : List I → Work (List I)
  | [] => ⟨[],0⟩
  | x::xs =>
    let r := without a xs
    ⟨if x=a then r.value else x::r.value,r.ticks+3⟩

theorem without_spec (a : I) (xs : List I) :
    (without a xs).value=xs.filter (fun x => decide (x≠a)) ∧ (without a xs).ticks=xs.length*3 := by
  induction xs with
  | nil => simp [without]
  | cons x xs ih =>
    by_cases h : x=a <;> simp [without,h,ih.1,ih.2,Nat.succ_mul]

def stepCost (b K : ℕ) := K*cmpCost b+K*3+2

def gather (b : ℕ) (f : I → ℚ) (hf : ∀ i,Fits (f i) b) (idx : I → ℕ) :
    ℕ → List I → Work (List I)
  | 0,_ => ⟨[],0⟩
  | _+1,[] => ⟨[],0⟩
  | k+1,a::xs =>
    let z := choose b f hf idx a xs
    let cut := without z.value (a::xs)
    let r := gather b f hf idx k cut.value
    ⟨z.value::r.value,z.ticks+cut.ticks+r.ticks+2⟩

theorem prefix_spec (b : ℕ) (f : I → ℚ) (hf : ∀ i,Fits (f i) b) (idx : I → ℕ)
    (hi : Function.Injective idx) (K k : ℕ) (xs : List I) (cap : xs.length ≤ K) :
    let r := gather b f hf idx k xs
    r.value.toFinset=ExecSelect.firstK f idx hi k xs.toFinset ∧ r.value.Nodup ∧
      (∀ i∈r.value,i∈xs) ∧ r.ticks ≤ k*stepCost b K := by
  induction k generalizing xs with
  | zero => simp [gather,ExecSelect.firstK]
  | succ k ih =>
    cases xs with
    | nil => simp [gather,ExecSelect.firstK]
    | cons a xs =>
      let z := choose b f hf idx a xs
      let cut := without z.value (a::xs)
      let r := gather b f hf idx k cut.value
      have has : (a::xs).toFinset.Nonempty := ⟨a,by simp⟩
      obtain ⟨ze,zc⟩ := choose_spec b f hf idx hi a xs
      change z.value=_ at ze
      change z.ticks ≤ _ at zc
      obtain ⟨de,dc⟩ := without_spec z.value (a::xs)
      change cut.value = _ at de
      change cut.ticks = _ at dc
      have hcut (i) : i∈cut.value ↔ i∈a::xs ∧ i≠z.value := by rw [de]; simp
      have size : cut.value.length ≤ K := by rw [de]; exact List.length_filter_le _ _ |>.trans cap
      have se : cut.value.toFinset=(a::xs).toFinset.erase z.value := by
        ext i; simp only [List.mem_toFinset,Finset.mem_erase,hcut,and_comm]
      obtain ⟨re,rd,rs,rc⟩ := ih cut.value size
      change r.value.toFinset=_ at re
      change r.value.Nodup at rd
      change ∀ i∈r.value,i∈cut.value at rs
      change r.ticks ≤ _ at rc
      have zm : z.value∈a::xs := by
        rw [ze]; exact List.mem_toFinset.mp (ExecSelect.argmin_spec f idx hi _ has).1
      refine ⟨?_,?_,?_,?_⟩
      · change (z.value::r.value).toFinset=_
        rw [List.toFinset_cons,re,se,ExecSelect.firstK,dif_pos has,ze]
      · exact List.nodup_cons.mpr ⟨fun h => ((hcut _).mp (rs _ h)).2 rfl,rd⟩
      · intro i h
        rcases List.mem_cons.mp h with h|h
        · exact h ▸ zm
        · exact ((hcut _).mp (rs _ h)).1
      · change z.ticks+cut.ticks+r.ticks+2 ≤ _
        have hc : xs.length ≤ K := (Nat.le_succ _).trans cap
        have bz := zc.trans (Nat.mul_le_mul_right (cmpCost b) hc)
        have bd := dc.le.trans (Nat.mul_le_mul_right 3 cap)
        have per : z.ticks+cut.ticks+2 ≤ stepCost b K := by unfold stepCost; omega
        rw [Nat.succ_mul]; omega

end UFL.FrontListPrefix
