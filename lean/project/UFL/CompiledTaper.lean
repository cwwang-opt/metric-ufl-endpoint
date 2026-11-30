import UFL.TaperProgram

/-! An explicit polynomial bound for constructing and evaluating every candidate
    of a full inverse-radius search. No loop is indexed by a rational height. -/
namespace UFL.CompiledTaper
open UFL.TaperProgram UFL.ScalarProgram UFL.ScoreBits UFL.RatHeight

def knotCount (N : ℕ) := 2*N+2
def knotWidth (N : ℕ) := 5*(N+1)
def rootWidth (N : ℕ) := 20+(N+1)*(100*(knotWidth N+4))
def trialWidth (N : ℕ) := knotWidth N+rootWidth N
def massWidth (N : ℕ) := 1+N*(trialWidth N+16)
def testedWidth (N : ℕ) := 2*trialWidth N+2*massWidth N+15
def lengthBound (N : ℕ) := 1+(knotCount N+knotCount N*knotCount N)*(testedWidth N+1)

theorem total_size (f : I → Expr) (sites : List I) (K : ℕ) (hf : ∀ i ∈ sites, size (f i) ≤ K) :
    size (total f sites) ≤ 1+sites.length*(K+1) := by
  induction sites with
  | nil => simp [total,size]
  | cons i is ih =>
    have ht := ih (fun j hj ↦ hf j (List.mem_cons_of_mem _ hj))
    have hi := hf i (by simp)
    simp only [total,size,List.length_cons,Nat.add_mul,Nat.one_mul]; omega

theorem knot_count (P : ℚ) (d : I → ℚ) (sites : List I) : (knots P d sites).length=knotCount sites.length := by
  simp [knots,knotCount]; omega

theorem knot_size (P : ℚ) (d : I → ℚ) (sites : List I) (e : Expr) (he : e ∈ knots P d sites) :
    size e ≤ knotWidth sites.length := by
  have hu := total_size (fun i ↦ Expr.node .div (.input 1) (.input (d i))) sites 3 (fun _ _ ↦ by rfl)
  simp only [knots,List.mem_cons,List.mem_append,List.mem_map] at he
  rcases he with rfl|rfl|(⟨i,_,rfl⟩|⟨i,_,rfl⟩) <;> simp only [size,knotWidth] <;> omega

theorem root_size (g P : ℚ) (d : I → ℚ) (sites : List I) (x y : Expr)
    (hx : size x ≤ knotWidth sites.length) (hy : size y ≤ knotWidth sites.length) :
    size (root g P d sites x y) ≤ rootWidth sites.length := by
  let N := sites.length
  let t := Expr.node .div (.node .add x y) (.input 2)
  have ht : size t ≤ 2*knotWidth N+3 := by dsimp [t,N,size]; omega
  have hu (i : I) : size (a P (d i) t) ≤ 6*knotWidth N+36 := by
    simp only [a,middle,lower,size]; omega
  have hv (i : I) : size (b P (d i) t) ≤ 4*knotWidth N+30 := by
    simp only [b,middle,lower,size]; omega
  have ha := total_size _ sites _ (fun i _ ↦ hu i)
  have hb := total_size _ sites _ (fun i _ ↦ hv i)
  change size (total (fun i ↦ a P (d i) t) sites) + 3 + 1 + size (total (fun i ↦ b P (d i) t) sites) + 1 ≤ rootWidth N
  change _ ≤ 1+N*(6*knotWidth N+36+1) at ha
  change _ ≤ 1+N*(4*knotWidth N+30+1) at hb
  unfold rootWidth; nlinarith only [ha,hb,Nat.zero_le (N*knotWidth N),Nat.zero_le (knotWidth N),Nat.zero_le N]

theorem candidate_count (g P : ℚ) (d : I → ℚ) (sites : List I) :
    (candidates g P d sites).length=knotCount sites.length+knotCount sites.length*knotCount sites.length := by
  let ks := knots P d sites
  have h (xs : List Expr) : (xs.flatMap (fun a ↦ ks.map (root g P d sites a))).length=xs.length*ks.length := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simp only [candidates,List.length_append,←knot_count P d sites]; exact congrArg (ks.length+·) (h ks)

theorem candidate_size (g P : ℚ) (d : I → ℚ) (sites : List I) (e : Expr) (he : e ∈ candidates g P d sites) :
    size e ≤ trialWidth sites.length := by
  simp only [candidates,List.mem_append,List.mem_flatMap,List.mem_map] at he
  rcases he with hk|⟨x,hx,y,hy,rfl⟩
  · exact (knot_size _ _ _ _ hk).trans (Nat.le_add_right _ _)
  · exact (root_size _ _ _ _ _ _ (knot_size _ _ _ _ hx) (knot_size _ _ _ _ hy)).trans (Nat.le_add_left _ _)

theorem accepted_size (g P : ℚ) (d : I → ℚ) (sites : List I) (q : Expr) (hq : size q ≤ trialWidth sites.length) :
    size (accepted g P d sites q) ≤ testedWidth sites.length := by
  have hterm (i : I) : size (.node .mul (.input g) (marginal P (d i) q)) ≤ trialWidth sites.length+15 := by
    simp only [marginal,size]; omega
  have hm : size (mass g P d sites q) ≤ massWidth sites.length := total_size _ _ _ (fun i _ ↦ hterm i)
  simp only [accepted,size,testedWidth]; omega

theorem best_size (g P : ℚ) (d : I → ℚ) (sites : List I) (qs : List Expr)
    (hq : ∀ q ∈ qs, size q ≤ trialWidth sites.length) :
    size (best g P d sites qs) ≤ 1+qs.length*(testedWidth sites.length+1) := by
  induction qs with
  | nil => simp [best,size]
  | cons q qs ih =>
    have ht := ih (fun z hz ↦ hq z (List.mem_cons_of_mem _ hz))
    have hs := accepted_size g P d sites q (hq q (by simp))
    simp only [best,size,List.length_cons,Nat.add_mul,Nat.one_mul]; omega

theorem search_size (g P : ℚ) (d : I → ℚ) (sites : List I) : size (search g P d sites) ≤ lengthBound sites.length := by
  simpa only [search,candidate_count,lengthBound] using best_size g P d sites _ (candidate_size g P d sites)

theorem total_leaves (u : ℕ) (f : I → Expr) (sites : List I) (hf : ∀ i ∈ sites, Leaves u (f i)) :
    Leaves u (total f sites) := by
  induction sites with
  | nil => exact zero_b _
  | cons i is ih => exact ⟨hf i (by simp),ih (fun j hj ↦ hf j (List.mem_cons_of_mem _ hj))⟩

theorem search_leaves (u : ℕ) (g P : ℚ) (d : I → ℚ) (sites : List I) (hu : 1 ≤ u)
    (hg : Fits g u) (hp : Fits P u) (hd : ∀ i, Fits (d i) u) : Leaves u (search g P d sites) := by
  have h0 := zero_b u
  have h1 := one_b u
  have h2 : Fits (2:ℚ) u := fits_mono (by unfold Fits; decide +kernel : Fits (2:ℚ) 1) hu
  have hk (q : Expr) (hq : q ∈ knots P d sites) : Leaves u q := by
    simp only [knots,List.mem_cons,List.mem_append,List.mem_map] at hq
    rcases hq with rfl|rfl|(⟨i,_,rfl⟩|⟨i,_,rfl⟩)
    · exact h0
    · exact ⟨h1,total_leaves _ _ _ (fun i _ ↦ ⟨h1,hd i⟩)⟩
    · exact ⟨⟨h1,hp⟩,hd i⟩
    · exact ⟨h1,hd i⟩
  have hc (q : Expr) (hq : q ∈ candidates g P d sites) : Leaves u q := by
    simp only [candidates,List.mem_append,List.mem_flatMap,List.mem_map] at hq
    rcases hq with h|⟨x,hx,y,hy,rfl⟩
    · exact hk _ h
    · let t := Expr.node .div (.node .add x y) (.input 2)
      have ht : Leaves u t := ⟨⟨hk _ hx,hk _ hy⟩,h2⟩
      have hl (i : I) : Leaves u (lower P (d i) t) := ⟨⟨ht,hd i⟩,h1,hp⟩
      have hm (i : I) : Leaves u (middle P (d i) t) := ⟨⟨h1,hl i⟩,h1,h1,ht,hd i⟩
      have ha (i : I) : Leaves u (a P (d i) t) := ⟨hl i,hm i,h1,hp⟩
      have hb (i : I) : Leaves u (b P (d i) t) := ⟨hm i,hd i,hp⟩
      exact ⟨⟨total_leaves _ _ _ (fun i _ ↦ ha i),h1,hg⟩,total_leaves _ _ _ (fun i _ ↦ hb i)⟩
  have he (q : Expr) (hq : Leaves u q) : Leaves u (accepted g P d sites q) := by
    have hm : Leaves u (mass g P d sites q) := total_leaves _ _ _ (fun i _ ↦ ⟨hg,h1,⟨⟨h1,hq,hd i⟩,h0⟩,hp⟩)
    exact ⟨⟨hq,h1,hq,h0⟩,⟨hm,h1⟩,h1,hm⟩
  have hall (qs : List Expr) (hq : ∀ q ∈ qs, Leaves u q) : Leaves u (best g P d sites qs) := by
    induction qs with
    | nil => exact h0
    | cons q qs ih => exact ⟨he _ (hq _ (by simp)),ih (fun z hz ↦ hq z (List.mem_cons_of_mem _ hz))⟩
  exact hall _ hc

theorem execution [Fintype I] [DecidableEq I] (g P : ℚ) (d : I → ℚ) (sites : List I)
    (hn : sites.Nodup) (ha : ∀ i, i ∈ sites) (u : ℕ) (hu : 1 ≤ u)
    (hg : Fits g u) (hp : Fits P u) (hd : ∀ i, Fits (d i) u) :
    let H := lengthBound sites.length*(u+1)
    let out := execute u H (search g P d sites) (search_leaves u g P d sites hu hg hp hd)
      (Nat.mul_le_mul_right _ (search_size g P d sites))
    out.value=UFL.TaperScan.run g P d sites ∧ out.cells ≤ lengthBound sites.length*perGate H :=
  ⟨(execute _ _ _ _ _).correct.trans (search_value _ _ _ sites hn ha),
   (execute_cost _ _ _ _ _).trans (Nat.mul_le_mul_right _ (search_size _ _ _ _))⟩

end UFL.CompiledTaper
