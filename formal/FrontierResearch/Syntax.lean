import FrontierResearch.Input

/-! Curry typing for the displayed TLCA rule. The machine needs only
the term grammar and two numerical functions from Input.
-/

namespace FrontierResearch

/-- Bound references count universal binders, not arrows. -/
inductive Ty where
  | atom (x : Nat)
  | ref (i : Nat)
  | arr (a b : Ty)
  | all (a : Ty)
  deriving DecidableEq

inductive Guard where
  | fresh (x : Nat)
  | scope (depth : Nat)

def Guard.down : Guard → Guard
  | .fresh x => .fresh x
  | .scope d => .scope (d+1)

def Guard.atomOK : Guard → Nat → Prop
  | .fresh x, y => x ≠ y
  | .scope _, _ => True

def Guard.refOK : Guard → Nat → Prop
  | .fresh _, _ => True
  | .scope d, i => i < d

def Ty.ok (g : Guard) : Ty → Prop
  | .atom x => g.atomOK x
  | .ref i => g.refOK i
  | .arr a b => a.ok g ∧ b.ok g
  | .all a => a.ok g.down

def Ty.close (x d : Nat) : Ty → Ty
  | .atom y => if x = y then .ref d else .atom y
  | .ref i => .ref i
  | .arr a b => .arr (a.close x d) (b.close x d)
  | .all a => .all (a.close x (d+1))

/-- At depth d there is no outer binder beyond the one being opened.
    The replacement is locally closed, so it needs no shifting. -/
def Ty.openAt (u : Ty) (d : Nat) : Ty → Ty
  | .atom y => .atom y
  | .ref i => if d = i then u else .ref i
  | .arr a b => .arr (Ty.openAt u d a) (Ty.openAt u d b)
  | .all a => .all (Ty.openAt u (d+1) a)

def forkCost (a b : Nat) : Nat :=
  if max a b = 0 then 0 else max a b + 1

def Ty.level (d : Nat) : Ty → Nat
  | .atom _ => 0
  | .ref i => if d = i then 1 else 0
  | .arr a b => forkCost (a.level d) (b.level d)
  | .all a => a.level (d+1)

abbrev Closed (a : Ty) := a.ok (.scope 0)
abbrev Clean (g : Guard) (Γ : List Ty) := ∀ a ∈ Γ, a.ok g

/-- All assumptions are checked at the outer boundary and when introduced. -/
inductive Deriv (n : Nat) : List Ty → Term → Ty → Prop where
  | var : Γ[i]? = some a → Deriv n Γ (.var i) a
  | lam : Closed a → Deriv n (a :: Γ) t b → Deriv n Γ (.lam t) (.arr a b)
  | app : Deriv n Γ f (.arr a b) → Deriv n Γ t a → Deriv n Γ (.app f t) b
  | gen : Clean (.fresh x) Γ → Deriv n Γ t a →
      Deriv n Γ t (.all (a.close x 0))
  | inst : Deriv n Γ t (.all b) → b.level 0 ≤ n → Closed u →
      Deriv n Γ t (Ty.openAt u 0 b)

def Typable (n : Nat) (t : Term) :=
  ∃ Γ a, Clean (.scope 0) Γ ∧ Deriv n Γ t a

theorem Deriv.mono (le : n ≤ m) (h : Deriv n Γ t a) : Deriv m Γ t a := by
  induction h with
  | var e => exact .var e
  | lam c _ ih => exact .lam c ih
  | app _ _ ih jh => exact .app ih jh
  | gen f _ ih => exact .gen f ih
  | inst _ k c ih => exact .inst ih (Nat.le_trans k le) c

theorem monotone (le : n ≤ m) (h : Typable n t) : Typable m t := by
  obtain ⟨Γ, a, c, p⟩ := h
  exact ⟨Γ, a, c, p.mono le⟩

end FrontierResearch
