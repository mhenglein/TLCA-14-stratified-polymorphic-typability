import FrontierResearch.LastSlotExact
import FrontierResearch.WidthExact

namespace FrontierResearch.LastPath
open Term Blot Width Redirect Prefix Hide Used Switch

/-- A spine to slot zero whose arguments make no use of that slot. -/
inductive Row : Nat → Term → Prop where
  | var : Row 0 (.var 0)
  | add : Row d t → Scoped 0 u → Row (d+1) (.app t u)

theorem Row.trailI (r : Row d t) (k : Nat) : Row (d+k) (trail k t) := by
  induction k generalizing d t with
  | zero => exact r
  | succ k ih =>
    rw [trail,show d+(k+1) = d+1+k by omega]
    exact ih (.add r Nat.zero_lt_one)

theorem Row.len (r : Row d t) (h : Thin 1 t u) (q : Line 0 l u) : l = d := by
  induction q generalizing d t with
  | head => rw [bound h] at r; cases r; rfl
  | more _ ih =>
    cases h with
    | app a _ =>
      cases r with
      | add r _ => exact congrArg Nat.succ (ih r a)

/-- A surviving call anywhere, before taking or placing any copy. -/
inductive At (d : Nat) : Nat → Term → Prop where
  | here : Line i d t → At d i t
  | fn : At d i t → At d i (.app t u)
  | arg : At d i t → At d i (.app u t)
  | body : At d (i+1) t → At d i (.lam t)

theorem At.source (q : Source j y i ρ s v) : At (j+1) i s := by
  induction q with
  | here p => exact .here (line p)
  | fn _ ih => exact .fn ih
  | arg _ ih => exact .arg ih
  | body _ ih => exact .body ih

theorem At.target (q : Target j k i y v s u) : At (j+k+1) i s := by
  induction q with
  | here p => exact .here (line p)
  | fn _ ih => exact .fn ih
  | arg _ ih => exact .arg ih
  | body _ ih => exact .body ih

theorem blocked (c : Scoped i t) (e : Thin (i+1) t s) (q : At d i s) : False := by
  induction q generalizing t with
  | here l =>
    induction l generalizing t with
    | head => rw [bound e] at c; exact (Nat.lt_irrefl _ c)
    | more _ ih => cases e with | app f _ => exact ih c.1 f
  | fn _ ih => cases e with | app f _ => exact ih c.1 f
  | arg _ ih => cases e with | app _ x => exact ih c.2 x
  | body _ ih => cases e with | lam a => exact ih c a

theorem Row.limit (r : Row d t) (e : Thin 1 t s) (p : At l 0 s) : l ≤ d := by
  induction r generalizing s with
  | var =>
    cases e <;> cases p with
    | here q => cases q; omega
  | add r c ih =>
    cases p with
    | here q => exact Nat.le_of_eq (Row.len (.add r c) e q)
    | fn p => cases e with | app f _ => exact Nat.le_succ_of_le (ih f p)
    | arg p => cases e with | app _ x => exact (blocked c x p).elim
    | body => cases e

theorem Row.takeFull (r : Row (j+1) t) (h : Thin 1 t s)
    (p : Source j 1 0 id s v) : Thin 1 t v := by
  cases p with
  | here => rwa [renId]
  | fn p =>
    cases r with
    | add a _ =>
      cases h with
      | app f _ => have := a.limit f (.source p); omega
  | arg p =>
    cases r with
    | add _ c =>
      cases h with
      | app _ x => exact (blocked c x (.source p)).elim
  | body => cases r; cases h

theorem Row.putFull (r : Row (j+k+1) t) (h : Thin 1 t s)
    (p : Target j k 0 1 v s u) : u = fill 1 v k := by
  cases p with
  | here => rfl
  | fn p =>
    cases r with
    | add a _ =>
      cases h with
      | app f _ => have := a.limit f (.target p); omega
  | arg p =>
    cases r with
    | add _ c =>
      cases h with
      | app _ x => exact (blocked c x (.target p)).elim
  | body => cases r; cases h

end FrontierResearch.LastPath
