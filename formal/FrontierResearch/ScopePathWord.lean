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

theorem plug (p : Path u w b t) : b.subst (single u) = t := by
  induction p with
  | hole => rfl
  | fn _ ih => rw [subst,ih,eraseArgument]
  | arg _ ih => rw [subst,eraseArgument,ih]

theorem misses (t : Term) (h : ∀ j, i ≠ ρ j) : Buried.uses i (t.ren ρ) = 0 := by
  induction t generalizing ρ i with
  | var => simp [ren,Buried.uses,h]
  | app _ _ l r => rw [ren,Buried.uses,l h,r h]
  | lam _ ih =>
    apply ih (ρ := liftIndex ρ) (i := i+1)
    intro j
    cases j with
    | zero => exact Nat.succ_ne_zero _
    | succ j => exact fun e => h j (Nat.succ.inj e)

theorem once (p : Path u w b t) : Buried.uses 0 b = 1 := by
  have z (v : Term) : Buried.uses 0 v.shift = 0 :=
    misses v (ρ := Nat.succ) (fun _ => Nat.zero_ne_add_one _)
  induction p with
  | hole => rfl
  | fn _ ih | arg _ ih => simp only [Buried.uses,ih,z,Nat.zero_add,Nat.add_zero]

theorem toSlot (h : Direct w) (p : Path u w b t) : SingleSlot u b t := by
  induction h generalizing b t with
  | here => cases p; exact .head
  | one =>
    cases p with
    | arg r => cases r; exact .input
  | push _ ih =>
    cases p with
    | fn r => exact .push (ih r)

theorem directSafe (n : Nat) (h : Direct w) : SafeInContext n w := by
  intro u b t p f
  apply LinearStep.exactOrder
  induction f with
  | hole => exact .root (toSlot h p)
  | lam _ ih => exact .body ih
  | fn _ _ ih => exact .fn ih
  | arg _ _ ih => exact .arg ih

end FrontierResearch.ScopePath
