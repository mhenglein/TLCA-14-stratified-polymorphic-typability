import FrontierResearch.RevealFixed

namespace FrontierResearch.Reveal
open Span Span.Tree Skip Term

theorem atBody {ts : List (Tree m)} {t : Tree m} {q : Fin m → Tree m} {h : Fin m → Nat}
    (s : Site t 0 (.lam (collect ts))) (f : ∀ u ∈ ts, Fixed q u ∧ u.Fits k h) :
    Fixed q t ∧ t.Fits k h := by
  cases s with
  | here e =>
    cases t with
    | later => exact (observer _ (Term.lam.inj e)).elim
    | _ => cases e
  | under w => exact inList w f

theorem inert {q : Fin m → Tree m} {h : Fin m → Nat}
    (final : Final u) (f : ∀ t, Site t 0 u → Fixed q t ∧ t.Fits k h)
    {t : Tree m} (z : Obtained u t) : Fixed q t ∧ t.Fits k h := by
  induction z with
  | see s p =>
    cases s with
    | nil => exact f _ p
    | cons r => exact (final r).elim
  | copy _ _ donor target x y =>
    have x := x f
    have y := y f
    have e := unchanged target ((designated y.1 target).trans (designated x.1 donor).symm)
    exact e ▸ y

theorem balanced {ts : List (Tree m)} {q : Fin m → Tree m} {h : Fin m → Nat}
    (final : Final (.lam (collect ts))) (f : ∀ u ∈ ts, Fixed q u ∧ u.Fits k h) :
    Span.Quiet (expanded m k (.lam (collect ts))) := by
  intro i e w
  have z := w.count (h := h) fun _ _ _ ⟨_,v,x⟩ => x.count (inert final (fun _ s => atBody s f) v).2
  omega

/-- An unchanged operator assembled from the supplied slots. -/
def hidden (k : Nat) : Tree 5 :=
  .join (Skip.trail k (.join (.slot 3) (.slot 0))) (.slot 1)

def waiting : Tree 5 := .later (.slot 2)

def tests (k : Nat) := [hidden k, ask k waiting 1]

def body (k : Nat) := Term.lam (collect (tests k))

theorem noStep (t : Tree 5) (j) (z : arity (t.term 1) = 0) (v : Final (t.term 1)) :
    arity ((Skip.trail j t).term 1) = 0 ∧ Final ((Skip.trail j t).term 1) := by
  induction j with
  | zero => exact ⟨z,v⟩
  | succ _ ih => exact ⟨rfl,ih.2.app .var ih.1⟩

theorem normal (k) : Final (body k) := by
  have x := noStep (.join (.slot 3) (.slot 0)) k rfl (Final.var.app .var rfl)
  have y := noStep (.join (.slot 0) waiting) k rfl (Final.var.app (.lam .var) rfl)
  have f : Final ((hidden k).term 1) := x.2.app .var x.1
  have g : Final ((ask k waiting 1).term 1) := y.2.app .var y.1
  exact .lam ((Final.var.app g rfl).app f rfl)

end FrontierResearch.Reveal
