import FrontierResearch.ContactProgram

/-! Observable choices in the untyped machine. This file uses no
correctness theorem, strategy or valuation. -/
namespace FrontierResearch.Contact
open Msg Reply Job

theorem Step.unique (p : Step js ks j t s r b) (q : Step js ks j t s r' b') :
    r = r' ∧ b = b' := by
  cases p <;> cases q <;> try exact ⟨rfl,rfl⟩
  · rename_i h _ l
    cases Option.some.inj (h.symm.trans l)
    exact ⟨rfl,rfl⟩
  all_goals rename_i h; exact False.elim h

/-- An intercept leaves one token and an empty replay. These first
two messages distinguish it from plain copying. -/
def ticket : Board → Option Nat
  | post _ (token i) :: replay [] _ _ _ :: _ => some i
  | _ => none

theorem Shows.unique (a : Active s x) (p : Shows s x k) (q : Shows s x l) : k = l := by
  obtain ⟨_,m⟩ := a
  exact (p _ m).symm.trans (q _ m)

theorem Both.unique (a : Active s x ∨ Active s y)
    (p : Both s x y k) (q : Both s x y l) : k = l :=
  a.elim (fun t => p.1.unique t q.1) (fun t => p.2.unique t q.2)

theorem dispatched (p : Answer n ks (some u) m t b f)
    (q : Answer n ks (some u) m t c g) : b = c ∧ f = g := by
  cases p <;> cases q <;> first | exact ⟨rfl,rfl⟩ | contradiction

theorem routed (a : Active s x ∨ Active s y)
    (p : Answer n ks none (replay srcs x r y) s b f)
    (q : Answer n ks none (replay srcs x r y) s c g)
    (e : ticket b = ticket c) : b = c ∧ f = g := by
  cases p with
  | intercept =>
    cases q <;> try contradiction
    cases Option.some.inj e
    exact ⟨rfl,rfl⟩
  | echo h _ | stars h | calls h _ =>
    cases q with
    | intercept => contradiction
    | echo k _ | stars k | calls k _ =>
      cases Both.unique a h k <;> exact ⟨rfl,rfl⟩

theorem tickets (p : Answer n ks none (replay srcs x r y) s b f) :
    ticket b ∈ none :: srcs.map some := by
  cases p with
  | intercept _ m => exact List.mem_cons_of_mem _ (List.mem_map_of_mem m)
  | _ => exact List.mem_cons_self

def route (srcs : List Nat) : Signal → Option Nat
  | .name i => if i ∈ srcs then some i else none
  | _ => none

theorem sourceTicket (m : post x u ∈ s)
    (p : Answer n ks none (replay srcs x r y) s b f) :
    ticket b = route srcs (signal u) := by
  cases p with
  | intercept h i => rw [h _ m,route,if_pos i]; rfl
  | echo h i => rw [h.1 _ m,route,if_neg i]; rfl
  | stars h | calls h _ => rw [h.1 _ m]; rfl

theorem forward (a : Active s x)
    (p : Answer n ks none (replay srcs x r y) s b f)
    (q : Answer n ks none (replay srcs x r y) s c g) : b = c ∧ f = g := by
  apply routed (.inl a) p q
  obtain ⟨_,m⟩ := a
  exact (sourceTicket m p).trans (sourceTicket m q).symm

end FrontierResearch.Contact
