import FrontierResearch.SkipControls

namespace FrontierResearch.Reveal
open Span Span.Tree Skip Term

/-- Every literal call to slot i has the designated first input. -/
def Fixed (q : Fin m → Tree m) : Tree m → Prop
  | .slot _ => True
  | .later t => Fixed q t
  | .join f a => Fixed q f ∧ Fixed q a ∧ ∀ i, f = .slot i → a = q i

theorem designated {t : Tree m} {q : Fin m → Tree m}
    (f : Fixed q t) (s : Change i a b t w) : a = q i := by
  induction s with
  | here => exact f.2.2 _ rfl
  | fn _ ih => exact ih f.1
  | arg _ ih => exact ih f.2.1
  | under _ ih => exact ih f

theorem unchanged (s : Change i a b t w) (e : a = b) : t = w := by
  subst b
  induction s with
  | here => rfl
  | fn _ ih | arg _ ih | under _ ih => rw [ih]

theorem faithful {t u : Tree m} (e : t.term o = u.term o) : t = u := by
  induction t generalizing u o with
  | slot i =>
    cases u with
    | slot j =>
      rw [term,term] at e
      exact congrArg slot (Fin.ext (Nat.add_right_cancel (Term.var.inj e)))
    | _ => cases e
  | later t ih =>
    cases u with
    | later v => exact congrArg Tree.later (ih (u := v) (o := o+1) (Term.lam.inj e))
    | _ => cases e
  | join f a x y =>
    cases u with
    | join g b =>
      obtain ⟨p,q⟩ := Term.app.inj e
      rw [x (u := g) (o := o) p,y (u := b) (o := o) q]
    | _ => cases e

theorem localFacts {t u : Tree m} {q : Fin m → Tree m} {h : Fin m → Nat}
    (s : Site t o (u.term o)) (f : Fixed q u ∧ u.Fits k h) :
    Fixed q t ∧ t.Fits k h := by
  induction u generalizing o with
  | slot =>
    rw [term] at s
    cases s with
    | here e => exact faithful (t := .slot _) e ▸ f
  | later u ih =>
    rw [term] at s
    cases s with
    | here e => exact faithful (t := .later _) e ▸ f
    | under p => exact ih p f
  | join u a x y =>
    rw [term] at s
    cases s with
    | here e => exact faithful (t := .join _ _) e ▸ f
    | fn p => exact x p ⟨f.1.1,f.2.1⟩
    | arg p => exact y p ⟨f.1.2.1,f.2.2.1⟩

theorem observer {t : Tree m} (ts : List (Tree m)) : collect ts ≠ t.term 1 := by
  induction ts generalizing t with
  | nil => intro e; cases t <;> cases e
  | cons _ _ ih =>
    intro e
    cases t with
    | join => exact ih (Term.app.inj e).1
    | _ => cases e

theorem inList {ts : List (Tree m)} {t : Tree m} {q : Fin m → Tree m} {h : Fin m → Nat}
    (s : Site t 1 (collect ts)) (f : ∀ u ∈ ts, Fixed q u ∧ u.Fits k h) :
    Fixed q t ∧ t.Fits k h := by
  induction ts with
  | nil => cases s with | here e => exact (observer [] e).elim
  | cons u ts ih =>
    rw [collect] at s
    cases s with
    | here e => exact (observer (u :: ts) e).elim
    | fn p => exact ih p fun _ v => f _ (List.mem_cons_of_mem _ v)
    | arg p => exact localFacts p (f u List.mem_cons_self)

end FrontierResearch.Reveal
