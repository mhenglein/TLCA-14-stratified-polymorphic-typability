import FrontierResearch.ScopePathWord
import FrontierResearch.ScopePathSupply

namespace FrontierResearch.ScopePath
open Ty Term Only Relay Switch Overlay Hide Crossing Shell

/-- Every letter adds one application and no new intervening binder. -/
def surround : List Dir → Term → Term
  | [], t => t
  | .arg::w, t => .app ident (surround w t)
  | .fn::w, t => .app (surround w t) ident

def countF : List Dir → Nat
  | [] => 0
  | .arg::w => countF w
  | .fn::w => countF w + 1

theorem surroundPath (w : List Dir) (h : Path u l b t) :
    Path u (w ++ l) (surround w b) (surround w t) := by
  induction w with
  | nil => exact h
  | cons d _ ih =>
    cases d with
    | fn => exact .fn (v := ident) ih
    | arg => exact .arg (v := ident) ih

theorem surroundMark (w : List Dir) (h : Mark s u b v) :
    Mark s u (surround w b) (surround w v) := by
  induction w with
  | nil => exact h
  | cons d _ ih =>
    cases d with
    | fn => exact .fn (v := ident) ih
    | arg => exact .arg (v := ident) ih

theorem surroundType (w : List Dir) (c : Clean (.scope 0) Γ)
    (h : Deriv n Γ t (extra (countF w + k) a)) :
    Deriv n Γ (surround w t) (extra k a) := by
  induction w generalizing k with
  | nil => simpa only [surround,countF,Nat.zero_add] using h
  | cons d w ih =>
    cases d with
    | fn =>
      rw [countF,Nat.succ_add] at h
      exact .app (ih (k := k+1) h) (weakenClosed (identityType n))
    | arg =>
      have x := ih (k := k) h
      exact .app (.lam (x.closed c) (.var rfl)) x

theorem surroundRun (w : List Dir) (h : Run t (hold (countF w + k) v)) :
    Run (surround w t) (hold k v) := by
  induction w generalizing k with
  | nil => simpa only [surround,countF,Nat.zero_add] using h
  | cons d w ih =>
    cases d with
    | fn =>
      rw [countF,Nat.succ_add] at h
      have z := Beta.root (b := (hold k v).shift) (u := ident)
      rw [eraseArgument] at z
      exact (ih (k := k+1) h).fn.trans (.one z)
    | arg => exact (Run.one (Beta.root (b := .var 0))).trans (ih h)

theorem idsPath (k : Nat) (h : Path u w b t) :
    Path u (List.replicate k .fn ++ w) (trail k b) (trail k t) := by
  induction k generalizing w b t with
  | zero => exact h
  | succ k ih =>
    rw [List.replicate_succ',List.append_assoc]
    exact ih (.fn (v := ident) h)

theorem idsMark (k : Nat) (h : Mark s u b v) : Mark s u (trail k b) (trail k v) := by
  induction k generalizing b v with
  | zero => exact h
  | succ k ih => exact ih (.fn (v := ident) h)

end FrontierResearch.ScopePath
