import FrontierResearch.PaddingRun

namespace FrontierResearch.Parity
open Term Ty Relay Hide

/-- False passes the two arguments unchanged, true reverses them.
Only the targets of the last two variable occurrences vary. -/
def gate (b : Bool) : Term :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var (if b then 0 else 1)))
    (.var (if b then 1 else 0)))))

def select (b : Bool) : Term := .lam (.lam (.var (if b then 0 else 1)))

abbrev Word := Nat → Bool

def chain (w : Word) : Nat → Term
  | 0 => select false
  | h+1 => .app (gate (w h)) (chain w h)

def odd (w : Word) : Nat → Bool
  | 0 => false
  | h+1 => if w h then !(odd w h) else odd w h

def input (w : Word) (h : Nat) :=
  Term.app dup (.app (.app (chain w h) dup) ident)

theorem closed (w : Word) (h : Nat) : Scoped 0 (input w h) := by
  have z : Scoped 0 dup := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  refine ⟨z,⟨?_,z⟩,Nat.zero_lt_one⟩
  induction h with
  | zero => exact Nat.lt_succ_self 1
  | succ h ih =>
    exact ⟨by cases e : w h <;> simp [gate,Scoped],ih⟩

theorem choose (b c : Bool) :
    Run (.app (gate b) (select c)) (select (if b then !c else c)) := by
  cases b <;> cases c <;>
    exact ⟨3,.cons .root (.cons (.body (.body (.fn .root))) (.cons (.body (.body .root)) .nil))⟩

theorem compute (w : Word) (h : Nat) : Run (chain w h) (select (odd w h)) := by
  induction h with
  | zero => exact .refl _
  | succ h ih => exact ih.arg.trans (choose (w h) (odd w h))

theorem evenFails (e : odd w h = false) (n : Nat) : ¬ Typable n (input w h) := by
  have c := compute w h
  rw [e] at c
  have r : Run (.app (.app (select false) dup) ident) dup :=
    (Run.one (.fn .root)).trans (.one .root)
  obtain ⟨_,s⟩ := (c.fn.fn.trans r).arg (v := dup)
  exact fun d => noLoop n (d.steps s)

/-- Type the permutation at the two actual argument types. -/
theorem thread (n : Nat) (w : Word) (h : Nat) (a b : Ty) (x : Closed a) (y : Closed b) :
    Deriv n [] (chain w h) (.arr a (.arr b (if odd w h then b else a))) := by
  induction h generalizing a b with
  | zero => exact .lam x (.lam y (.var rfl))
  | succ h ih =>
    simp only [chain,odd]
    by_cases e : w h = false
    · simp only [e, Bool.false_eq_true, ↓reduceIte]
      have m := ih a b x y
      exact .app (.lam (m.closed (by simp [Clean]))
        (.lam x (.lam y (.app (.app (.var rfl) (.var rfl)) (.var rfl))))) m
    · simp only [show w h = true by simpa using e, ↓reduceIte]
      have m := ih b a y x
      change Deriv n [] _ (.arr a (.arr b (if !(odd w h) then b else a)))
      rw [show (if !(odd w h) then b else a) = (if odd w h then a else b) by
        cases odd w h <;> rfl]
      exact .app (.lam (m.closed (by simp [Clean]))
        (.lam x (.lam y (.app (.app (.var rfl) (.var rfl)) (.var rfl))))) m

theorem exactOrder (pos : 2 ≤ n) (w : Word) (h : Nat) :
    Typable n (input w h) ↔ odd w h = true := by
  have p : Closed polyId := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  have v : Deriv n [polyId] (.var 0) polyId := .var rfl
  have d : Deriv n [] dup (.arr polyId polyId) :=
    .lam p (.app (.inst (b := .arr (.ref 0) (.ref 0)) v pos p) v)
  constructor
  · intro t
    cases e : odd w h
    · exact (evenFails e n t).elim
    · rfl
  · intro e
    have z := thread n w h (.arr polyId polyId) polyId ⟨p,p⟩ p
    rw [e] at z
    exact ⟨[],_,by simp [Clean],.app d (.app (.app z d) (identityType n))⟩

end FrontierResearch.Parity
