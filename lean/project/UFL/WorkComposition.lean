import UFL.BoundaryMeter

namespace UFL.BoundaryMeter

def Work.follows (x : Work A) (v : A) (budget : ℕ) := x.value=v ∧ x.ticks ≤ budget

def Work.bind (x : Work A) (f : A → Work B) : Work B :=
  let y := f x.value
  ⟨y.value,x.ticks+y.ticks⟩

theorem Work.comp {x : Work A} {a : A} {b c : ℕ} (hx : x.follows a b)
    (f : A → Work B) (g : A → B) (hf : ∀ v,(f v).follows (g v) c) :
    (x.bind f).follows (g a) (b+c) :=
  ⟨(hf x.value).1.trans (congrArg g hx.1),Nat.add_le_add hx.2 (hf x.value).2⟩

theorem Work.retarget {x : Work A} {a a' : A} {b b' : ℕ} (h : x.follows a b)
    (e : a=a') (c : b=b') : x.follows a' b' := ⟨h.1.trans e,h.2.trans_eq c⟩

def observe (r : A × ℕ) (f : A → B) (g : B → C) : Work C := ⟨g (f r.1),r.2⟩

theorem observe_spec (r : A × ℕ) (f : A → B) (g : B → C) (s : B) (b : ℕ)
    (he : f r.1=s) (hw : r.2 ≤ b) : (observe r f g).follows (g s) b :=
  ⟨congrArg g he,hw⟩

end UFL.BoundaryMeter
