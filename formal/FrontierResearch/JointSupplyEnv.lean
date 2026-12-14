import FrontierResearch.JointSupplyCompile

namespace FrontierResearch.JointSupply
open Ty MixedLower

def Handles (n : Nat) (y : Ty) (d q : Series) :=
  ∀ ⦃u v j⦄, Opens n y (.arr u v) j → Link n d (witness n u) →
    Present (witness n u) → Link n q (witness n v)

/-- Every opening of y must keep the domain beyond p−1 positions and
compare the common result into the result at this use. -/
def Shared (p : Nat) (y : Ty) (d q : Series) :=
  ∃ a, Closed a ∧ Trim (p+2) a ∧ d = witness (p+2) a ∧
    ∀ ⦃u v j⦄, Opens (p+2) y (.arr u v) j →
      Redirect.Aligned (p-1) a u ∧ Link (p+2) q (witness (p+2) v)

/-- A call supplies a mark even after any allowed restoration. Neither
the surrounding environment nor a particular subterm is selected. -/
def Supports (p : Nat) (y : Ty) :=
  ∃ u z k, Opens (p+2) y (.arr u z) k ∧ Present (witness (p+2) u) ∧
    ∀ ⦃b⦄, Closed b → Trim (p+2) b → Redirect.Aligned (p-1) b u →
      Present (witness (p+2) b)

def HeadSupport (n : Nat) (y : Ty) (a : Series) (d : Nat) :=
  Feeds n a d ∧ ∃ u z k, Opens n y (.arr u z) k ∧ Link n (a.drop d) (witness n u) ∧
    Present (witness n u)

def From (n : Nat) (y : Ty) (q : Series) : Role Series → Prop
  | .value => q = witness n y
  | .head r d => HeadSupport n y r d → Handles n y (r.drop d) q
  | .input v => Supports (n-2) y → Shared (n-2) y q v
  | .spare => True

def To (p : Nat) (y : Ty) (q : Series) : Role Series → Prop
  | .value => y = model p q
  | .head r d => ∃ u, Valid (p+2) u ∧ Link (p+2) (r.drop d) u ∧ y = .arr (model p u) (model p q)
  | .input v => y = .arr (model p q) (model p v)
  | .spare => True

structure Env (n : Nat) (R : Ty → Series → Role Series → Prop)
    (s : Modes m) (Γ : List Ty) (a : Fin m → Series) : Prop where
  valid : ∀ i, Valid n (a i)
  present : ∀ i, Present (a i)
  get : ∀ i, ∃ y, Γ[i.val]? = some y ∧ R y (a i) ((s i).map a)

theorem Env.extendAt (z : Env n R s Γ a) (g : Valid n b) (h : Present b)
    (v : R y b (t.map a)) :
    Env n R (extend s t) (y::Γ) (push b a) := by
  refine ⟨pushAll g z.valid,pushAll h z.present,?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    refine ⟨y,rfl,?_⟩
    cases t <;> simpa [extend,Role.map] using v
  | succ i =>
    obtain ⟨u,w,r⟩ := z.get i
    refine ⟨u,w,?_⟩
    cases e : s i <;> rw [e] at r <;> simpa [extend,Role.map,e] using r

theorem Env.pair (z : Env n R s Γ a)
    (g : Valid n b) (h : Present b) (g' : Valid n r) (h' : Present r)
    (v : R y b (.input r)) (f : R u r .spare) :
    Env n R (double s) (u::y::Γ) (push r (push b a)) := by
  refine ⟨pushAll g' (pushAll g z.valid),pushAll h' (pushAll h z.present),?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨u,rfl,f⟩
  | succ i =>
    cases i using Fin.cases with
    | zero => exact ⟨y,rfl,v⟩
    | succ i =>
      obtain ⟨t,w,p⟩ := z.get i
      refine ⟨t,w,?_⟩
      cases e : s i <;> rw [e] at p <;> simpa [double,Role.map,e] using p

theorem Env.lower (z : Env n (From n) s Γ a) (g : Trim n x)
    (h : Present (witness n x)) :
    Env n (From n) (extend s .value) (x::Γ) (push (witness n x) a) :=
  z.extendAt (MixedLower.valid g) h rfl

theorem Env.upper (z : Env (p+2) (To p) s Γ a) (g : Valid (p+2) b) (h : Present b) :
    Env (p+2) (To p) (extend s .value) (model p b::Γ) (push b a) :=
  z.extendAt g h rfl

theorem Env.value (z : Env n R s Γ a) (h : s i = .value) :
    ∃ y, Γ[i.val]? = some y ∧ R y (a i) .value := by
  simpa [h,Role.map] using z.get i

theorem Env.function (z : Env n R s Γ a) (h : s i = .head r d) :
    ∃ y, Γ[i.val]? = some y ∧ R y (a i) (.head (a r) d) := by
  simpa [h,Role.map] using z.get i

theorem Env.input (z : Env n R s Γ a) (h : s i = .input j) :
    ∃ y, Γ[i.val]? = some y ∧ R y (a i) (.input (a j)) := by
  simpa [h,Role.map] using z.get i

end FrontierResearch.JointSupply
