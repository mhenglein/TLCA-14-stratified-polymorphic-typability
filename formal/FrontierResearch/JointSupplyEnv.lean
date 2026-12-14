import FrontierResearch.JointSupplyCompile

namespace FrontierResearch.JointSupply
open Ty MixedLower

/-- At a function whose inputs have the indicated common source, every
opening used with such an input must return an instance of the shared row. -/
def Handles (n : Nat) (y : Ty) (d q : Series) :=
  ∀ ⦃u v j⦄, Opens n y (.arr u v) j → Link n d (witness n u) →
    Present (witness n u) → Link n q (witness n v)

def From (n : Nat) (y : Ty) (q : Series) : Option Series → Prop
  | none => q = witness n y
  | some d => Handles n y d q

/-- In the converse the parameter of an actual function has one
chosen row. Rebuild all its arguments at that row. -/
def To (p : Nat) (y : Ty) (q : Series) : Option Series → Prop
  | none => y = model p q
  | some d => ∃ u, Valid (p+2) u ∧ Link (p+2) d u ∧ y = .arr (model p u) (model p q)

def source (a : Fin m → Series) (o : Option (Fin m × Nat)) :=
  o.map fun e => (a e.1).drop e.2

structure Env (n : Nat) (R : Ty → Series → Option Series → Prop)
    (s : Modes m) (Γ : List Ty) (a : Fin m → Series) : Prop where
  valid : ∀ i, Valid n (a i)
  present : ∀ i, Present (a i)
  get : ∀ i, ∃ y, Γ[i.val]? = some y ∧ R y (a i) (source a (s i))

theorem Env.extendAt (z : Env n R s Γ a) (g : Valid n b) (h : Present b)
    (v : R y b (source a t)) :
    Env n R (extend s t) (y::Γ) (push b a) := by
  refine ⟨pushAll g z.valid,pushAll h z.present,?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    refine ⟨y,rfl,?_⟩
    simpa [extend,source,Function.comp_def] using v
  | succ i =>
    obtain ⟨u,w,r⟩ := z.get i
    refine ⟨u,w,?_⟩
    simpa [extend,source,Function.comp_def] using r

theorem Env.lower (z : Env n (From n) s Γ a) (g : Trim n x)
    (h : Present (witness n x)) :
    Env n (From n) (extend s none) (x::Γ) (push (witness n x) a) :=
  z.extendAt (MixedLower.valid g) h rfl

theorem Env.upper (z : Env (p+2) (To p) s Γ a) (g : Valid (p+2) b) (h : Present b) :
    Env (p+2) (To p) (extend s none) (model p b::Γ) (push b a) :=
  z.extendAt g h rfl

theorem Env.value (z : Env n R s Γ a) (h : s i = none) :
    ∃ y, Γ[i.val]? = some y ∧ R y (a i) none := by
  simpa [h,source] using z.get i

theorem Env.function (z : Env n R s Γ a) (h : s i = some (r,d)) :
    ∃ y, Γ[i.val]? = some y ∧ R y (a i) (some ((a r).drop d)) := by
  simpa [h,source] using z.get i

theorem pullInput {s : Fin m → Series} (h : Link n x y)
    (v : Read n (push y s) t z) : Read n (push x s) t z := by
  apply v.pull
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => simp only [pushSucc]; exact Link.refl _ _

end FrontierResearch.JointSupply
