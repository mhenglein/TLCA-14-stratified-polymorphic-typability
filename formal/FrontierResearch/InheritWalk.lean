import FrontierResearch.InheritJoint

namespace FrontierResearch.Inherit
open Term Uniform Switch

/-- Reduce as much or as little as desired. A descent counts only
when following the current outer binder to one of its inputs. -/
inductive Walk : Nat → Term → Term → Prop where
  | finish : Steps k t u → Walk 0 t u
  | enter : Steps k t (.lam a) → Site 0 a v → Walk j v u → Walk (j+1) t u

theorem move (ok : Joint n h u v) (r : Steps k u w) : Joint n h w v := by
  induction r with
  | nil => exact ok
  | cons s _ ih => exact ih (ok.step s)

/-- Equal numbers of descents matter. No matching of reduction lengths,
call addresses or ambient contexts is required. -/
theorem together (pos : 1 ≤ n) (ok : Joint n dup t v)
    (l : Walk j t x) (r : Walk j v y) : Joint n dup x y := by
  induction l generalizing v with
  | finish a =>
    cases r with
    | finish b => exact (move (move ok a).swap b).swap
  | enter a f _ ih =>
    cases r with
    | enter b g q =>
      have p := (move (move ok a).swap b).swap
      exact ih (pass .here f g pos p) q

theorem descend (pos : 1 ≤ n) (sc : SelfCall 0 m)
    (ok : Typable n (.app (.lam m) t)) (l : Walk (j+1) t x) (r : Walk (j+1) t y) :
    Joint n dup x y := by
  cases l with
  | enter a f p =>
    cases r with
    | enter b g q =>
      have d := (move (move (start ok) a).swap b).swap
      exact together pos (pass sc f g pos d) p q

/-- A direct operation on terms at any two positive, equal depths. -/
theorem observed (pos : 2 ≤ n) (r : Steps k t v) (i : Inside (.app (.lam m) u) v)
    (sc : SelfCall 0 m) (p : Walk (j+1) u x) (q : Walk (j+1) u y)
    (ok : Typable n t) (d : Nat) : Typable n (test d dup x y) :=
  (descend (by omega) sc ((ok.steps r).inside i) p q).build d pos

/-- Comparing two untyped endpoints can now use the exclusion in C041.
Here the right endpoint ignores one input, then returns the first
of at least two further inputs. -/
theorem conflict (sc : SelfCall 0 m) (p : Walk (j+1) u ident)
    (q : Walk (j+1) u (constant (k+1))) (n : Nat) :
    ¬ Typable n (.app (.lam m) u) := by
  intro d
  have h := monotone (Nat.le_max_right 1 n) d
  exact Tail.impossible (Nat.succ_pos k) (descend (Nat.le_max_left _ _) sc h p q)

end FrontierResearch.Inherit
