import Std

/-! Integer implementation of a positive-radius taper column after scaling
    distances to nonnegative integers. The zero-radius tie rule is separate.
    `a/b` is the taper coefficient; `r.num/r.den` is the inverse radius. -/

namespace UFL.TaperBits

structure Frac where
  num : Nat
  den : Nat
  deriving Repr, BEq, DecidableEq

def numerator (a b : Nat) (r : Frac) (d : Nat) : Nat :=
  min (a*r.den) (b*(r.den-r.num*d))

def denominator (a : Nat) (r : Frac) : Nat := a*r.den

def column (a b : Nat) (r : Frac) (ds : List Nat) : List Nat := ds.map (numerator a b r)

def admissible (a b delta : Nat) (ds : List Nat) (r : Frac) : Bool :=
  decide (0 < r.num ∧ 0 < r.den ∧ (column a b r ds).sum = delta*denominator a r)

structure Stats where
  high : Nat
  middle : Nat
  dist : Nat
  deriving Repr

/-- The open interval immediately to the right of a knot assigns equality at
    the first breakpoint to the middle, and at the second breakpoint to zero. -/
def classify (a b : Nat) (t : Frac) : List Nat → Stats
  | [] => ⟨0,0,0⟩
  | d :: ds =>
    let v := classify a b t ds
    if b*t.num*d < (b-a)*t.den then ⟨v.high+1,v.middle,v.dist⟩
    else if t.num*d < t.den then ⟨v.high,v.middle+1,v.dist+d⟩ else v

def lineRoot (a b delta : Nat) (s : Stats) : Frac :=
  ⟨b*s.middle-a*(delta-s.high),b*s.dist⟩

def breaks (a b : Nat) : List Nat → List Frac
  | [] => []
  | d :: ds => if d = 0 then breaks a b ds else ⟨b-a,b*d⟩ :: ⟨1,d⟩ :: breaks a b ds

def knots (a b : Nat) (ds : List Nat) : List Frac := ⟨0,1⟩ :: breaks a b ds

def proposals (a b delta : Nat) (ds : List Nat) : List Frac :=
  (knots a b ds).flatMap (fun t ↦ [t,lineRoot a b delta (classify a b t ds)])

def later (f g : Frac) : Bool := f.num*g.den > g.num*f.den

def select (a b delta : Nat) (ds : List Nat) : List Frac → Option Frac
  | [] => none
  | r :: rs =>
    let next := select a b delta ds rs
    if admissible a b delta ds r then
      match next with
      | none => some r
      | some s => if later r s then some r else some s
    else next

def solve (a b delta : Nat) (ds : List Nat) : Option Frac :=
  select a b delta ds (proposals a b delta ds)

theorem selected_valid (a b delta : Nat) (ds : List Nat) (xs : List Frac) (r : Frac)
    (h : select a b delta ds xs = some r) : admissible a b delta ds r = true ∧ r ∈ xs := by
  induction xs with
  | nil => simp [select] at h
  | cons f xs ih =>
    cases hx : select a b delta ds xs with
    | none =>
      by_cases hv : admissible a b delta ds f = true
      · simp [select,hx,hv] at h; subst r; simp [hv]
      · simp [select,hx,hv] at h
    | some g =>
      by_cases hv : admissible a b delta ds f = true <;> by_cases hgt : later f g = true
      all_goals simp [select,hx,hv,hgt] at h
      all_goals first | (subst r; exact ⟨hv,by simp⟩) | (subst g; have hh := ih hx; exact ⟨hh.1,List.mem_cons_of_mem _ hh.2⟩)

/-- The output column is a probability vector with the exact required sum
    when all entries are divided by the single positive denominator a*r.den. -/
theorem solve_sound (a b delta : Nat) (ds : List Nat) (r : Frac) (ha : 0 < a)
    (h : solve a b delta ds = some r) :
    (0 < denominator a r ∧ (column a b r ds).sum = delta*denominator a r) ∧
      ∀ q ∈ column a b r ds, q ≤ denominator a r := by
  have hv := (selected_valid _ _ _ _ _ _ h).1
  simp only [admissible,decide_eq_true_eq] at hv
  constructor
  · exact ⟨Nat.mul_pos ha hv.2.1,hv.2.2⟩
  · intro q hq
    obtain ⟨d,_,he⟩ := List.mem_map.mp hq
    subst q
    exact Nat.min_le_left _ _

theorem classify_size (a b : Nat) (r : Frac) (ds : List Nat) (D : Nat)
    (h : ∀ d ∈ ds, d ≤ D) :
    (classify a b r ds).high + (classify a b r ds).middle ≤ ds.length ∧
      (classify a b r ds).dist ≤ ds.length*D := by
  induction ds with
  | nil => simp [classify]
  | cons d ds ih =>
    have hi := ih (fun z hz ↦ h z (List.mem_cons_of_mem _ hz))
    have hd := h d (by simp)
    simp only [classify,List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> (try split) <;> (try dsimp only) <;> omega

def Cap (K : Nat) (r : Frac) : Prop := r.num ≤ K^2 ∧ r.den ≤ K^3

private theorem power_step (K : Nat) (hk : 1 ≤ K) (e : Nat) : K^e ≤ K^(e+1) := by
  rw [Nat.pow_succ]
  simpa using Nat.mul_le_mul_left (K^e) hk

private theorem le_sq (K : Nat) (hk : 1 ≤ K) : K ≤ K^2 := by simpa using power_step K hk 1

theorem line_cap (a b delta : Nat) (s : Stats) (K : Nat)
    (hb : b ≤ K) (hm : s.middle ≤ K) (hd : s.dist ≤ K^2) : Cap K (lineRoot a b delta s) := by
  have hn := Nat.mul_le_mul hb hm
  have hz := Nat.mul_le_mul hb hd
  simp only [Cap,lineRoot,Nat.pow_two]
  constructor
  · omega
  · simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hz

theorem knot_cap (a b : Nat) (ds : List Nat) (K : Nat) (hk : 1 ≤ K) (hb : b ≤ K)
    (hd : ∀ d ∈ ds, d ≤ K) : ∀ r ∈ knots a b ds, Cap K r := by
  have h₂ := le_sq K hk
  have h₃ : K^2 ≤ K^3 := power_step K hk 2
  have base : ∀ t ∈ breaks a b ds, Cap K t := by
    induction ds with
    | nil => simp [breaks]
    | cons d ds ih =>
      have ht := ih (fun z hz ↦ hd z (List.mem_cons_of_mem _ hz))
      have hv := hd d (by simp)
      have prod : b*d ≤ K^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul hb hv
      intro t hm
      by_cases hz : d = 0
      · simp [breaks,hz] at hm; exact ht _ hm
      · simp only [breaks,hz,ite_false,List.mem_cons] at hm
        rcases hm with he | he | he
        · subst t; unfold Cap; simp only; omega
        · subst t; unfold Cap; simp only; omega
        · exact ht _ he
  intro r hr
  rcases List.mem_cons.mp hr with he | he
  · subst r; unfold Cap; simp only; omega
  · exact base _ he

theorem proposal_cap (a b delta : Nat) (ds : List Nat) (K : Nat) (hk : 1 ≤ K)
    (hb : b ≤ K) (hm : ds.length ≤ K) (hd : ∀ d ∈ ds, d ≤ K) :
    ∀ r ∈ proposals a b delta ds, Cap K r := by
  intro r hr
  obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with he | he
  · subst r; exact knot_cap a b ds K hk hb hd t ht
  · subst r
    have hs := classify_size a b t ds K hd
    apply line_cap _ _ _ _ K hb (by omega)
    exact Nat.le_trans hs.2 (by simpa [Nat.pow_two] using Nat.mul_le_mul_right K hm)

/-- Unreduced operands of the clipping formula and of the probability check.
    Consequently its common denominator is bounded before any gcd reduction. -/
theorem clip_operands (a b d K : Nat) (r : Frac) (hr : Cap K r) (ha : a ≤ K)
    (hb : b ≤ K) (hd : d ≤ K) :
    r.num*d ≤ K^3 ∧ denominator a r ≤ K^4 ∧ b*(r.den-r.num*d) ≤ K^4 ∧
      numerator a b r d ≤ K^4 := by
  have h₁ : r.num*d ≤ K^3 := by simpa [Nat.pow_succ] using Nat.mul_le_mul hr.1 hd
  have h₂ : a*r.den ≤ K^4 := by simpa [Nat.pow_succ,Nat.mul_comm] using Nat.mul_le_mul ha hr.2
  have h₃ : b*r.den ≤ K^4 := by simpa [Nat.pow_succ,Nat.mul_comm] using Nat.mul_le_mul hb hr.2
  refine ⟨h₁,h₂,Nat.le_trans (Nat.mul_le_mul_left b (Nat.sub_le _ _)) h₃,?_⟩
  exact Nat.le_trans (Nat.min_le_left _ _) h₂

theorem sum_bound (ds : List Nat) (f : Nat → Nat) (B : Nat) (h : ∀ d ∈ ds, f d ≤ B) :
    (ds.map f).sum ≤ ds.length*B := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have ht := ih (fun z hz ↦ h z (List.mem_cons_of_mem _ hz))
    have hd := h d (by simp)
    simp [Nat.add_mul] at *
    omega

theorem column_operands (a b delta K : Nat) (r : Frac) (ds : List Nat) (hr : Cap K r)
    (ha : a ≤ K) (hb : b ≤ K) (hm : ds.length ≤ K) (hδ : delta ≤ K)
    (hd : ∀ d ∈ ds, d ≤ K) :
    (column a b r ds).sum ≤ K^5 ∧ delta*denominator a r ≤ K^5 := by
  have sz := sum_bound ds (numerator a b r) (K^4) (fun d h ↦ (clip_operands _ _ _ _ _ hr ha hb (hd d h)).2.2.2)
  have den := (clip_operands a b 0 K r hr ha hb (Nat.zero_le _)).2.1
  have he : K*K^4 = K^5 := by rw [Nat.mul_comm K (K^4)]; rfl
  exact ⟨Nat.le_trans sz (he ▸ Nat.mul_le_mul_right (K^4) hm),
    he ▸ Nat.mul_le_mul hδ den⟩

theorem comparison_cap (K : Nat) (r s : Frac) (hr : Cap K r) (hs : Cap K s) :
    r.num*s.den ≤ K^5 ∧ s.num*r.den ≤ K^5 := by
  have h : K^2*K^3 = K^5 := (Nat.pow_add K 2 3).symm
  exact ⟨h ▸ Nat.mul_le_mul hr.1 hs.2,h ▸ Nat.mul_le_mul hs.1 hr.2⟩

theorem selection_size (a b delta : Nat) (ds : List Nat) :
    (proposals a b delta ds).length ≤ 2*(2*ds.length+1) := by
  have hb : (breaks a b ds).length ≤ 2*ds.length := by
    induction ds with
    | nil => simp [breaks]
    | cons d ds ih =>
      by_cases he : d = 0 <;> simp [breaks,he,Nat.mul_add] <;> omega
  have hh (xs : List Frac) :
      (xs.flatMap (fun t ↦ [t,lineRoot a b delta (classify a b t ds)])).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons t xs ih => simp [ih,Nat.mul_add,Nat.add_comm]; omega
  simp only [proposals,hh,knots,List.length_cons]
  omega

#guard (solve 1 2 2 [0,1,2,4]).isSome
#guard (solve 1 3 2 [0,2,2,9]).isSome
-- A whole interval has the required mass; its right endpoint must be chosen.
#guard (solve 1 2 2 [0,1,9]) = some ⟨1,2⟩

end UFL.TaperBits
