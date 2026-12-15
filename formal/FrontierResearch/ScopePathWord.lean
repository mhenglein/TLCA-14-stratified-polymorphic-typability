import FrontierResearch.CrossingBoundary

namespace FrontierResearch.ScopePath
open Ty Term Only Relay Switch Overlay Hide Crossing Shell

inductive Dir where
  | fn
  | arg
  deriving DecidableEq, Repr

/-- Follow the word from the root. The same siblings appear on both sides,
with one shift in the body to cross the new outer binder. -/
inductive Path (u : Term) : List Dir → Term → Term → Prop where
  | hole : Path u [] (.var 0) u
  | fn : Path u w b t → Path u (.fn::w) (.app b (Term.shift v)) (.app t v)
  | arg : Path u w b t → Path u (.arg::w) (.app (Term.shift v) b) (.app v t)

inductive Direct : List Dir → Prop where
  | here : Direct []
  | one : Direct [.arg]
  | push : Direct w → Direct (.fn::w)

def Safe (n : Nat) (w : List Dir) :=
  ∀ ⦃u b t⦄, Path u w b t → (Typable n (.app (.lam b) u) ↔ Typable n t)

def SafeInContext (n : Nat) (w : List Dir) :=
  ∀ ⦃u b t⦄, Path u w b t → ∀ f : Context,
    Typable n (f.fill (.app (.lam b) u)) ↔ Typable n (f.fill t)

end FrontierResearch.ScopePath
