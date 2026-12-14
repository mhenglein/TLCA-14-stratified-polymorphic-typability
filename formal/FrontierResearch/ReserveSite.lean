import FrontierResearch.ReserveSim

namespace FrontierResearch.Reserve
open Span Span.Tree Reveal Term

theorem absent {t : Tree m} (l : i < o) (s : Site t o (delay i k)) : False := by
  induction k generalizing i o t with
  | zero =>
    rw [delay] at s
    cases s with
    | here e =>
      cases t with
      | slot =>
        have := Term.var.inj e
        omega
      | _ => cases e
  | succ k ih =>
    rw [delay] at s
    cases s with
    | here e =>
      cases t with
      | later t => exact ih (t := t) (Nat.succ_lt_succ l) (.here (Term.lam.inj e))
      | _ => cases e
    | under y => exact ih (Nat.succ_lt_succ l) y

theorem noFirst {t : Tree m} (s : Site t o (first k)) : False := by
  rw [first] at s
  cases s with
  | here e =>
    cases t with
    | later t => exact absent (t := t) (Nat.zero_lt_succ o) (.here (Term.lam.inj e))
    | _ => cases e
  | under y => exact absent (Nat.zero_lt_succ o) y

theorem same {t w : Tree m} (s : Plug k o t (w.term o)) : t = w := by
  generalize e : w.term o = v at s
  induction s with
  | keep => exact (faithful e).symm
  | put => exact (noFirst (.here e.symm)).elim
  | under _ ih =>
    cases w with
    | later => exact congrArg Tree.later (ih (Term.lam.inj e))
    | _ => cases e
  | fn _ _ l r =>
    cases w with
    | join =>
      obtain ⟨x,y⟩ := Term.app.inj e
      rw [l x,r y]
    | _ => cases e

theorem pieces (p : Good k h (.join f a) d) :
    (∃ i, Good k h f i) ∧ ∃ j, Good k h a j := by
  cases p with
  | call v _ => exact ⟨⟨_,.slot⟩,_,v⟩
  | skip u v => exact ⟨⟨_,u⟩,_,v⟩

theorem localGood (p : Good k h t d) (x : Plug k o t u) (s : Site w o u) :
    ∃ j, Good k h w j := by
  induction t generalizing o u d with
  | slot =>
    cases x with
    | put => exact (noFirst s).elim
    | keep =>
      rw [term] at s
      cases s with
      | here e => exact ⟨_,faithful (t := .slot _) e ▸ p⟩
  | later t ih =>
    obtain ⟨_,rfl,a⟩ := putLater x
    cases s with
    | here e => exact ⟨_,same (w := w) (e ▸ Plug.under a) ▸ p⟩
    | under v =>
      cases p with
      | later q => exact ih q a v
  | join f a l r =>
    obtain ⟨_,_,rfl,b,c⟩ := putJoin x
    obtain ⟨⟨_,y⟩,_,z⟩ := pieces p
    cases s with
    | here e => exact ⟨_,same (w := w) (e ▸ Plug.fn b c) ▸ p⟩
    | fn v => exact l y b v
    | arg v => exact r z c v

end FrontierResearch.Reserve
