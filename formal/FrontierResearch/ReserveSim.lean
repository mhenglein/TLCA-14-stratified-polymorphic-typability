import FrontierResearch.ReserveShift

namespace FrontierResearch.Reserve
open Span Span.Tree Reveal Term Shell

theorem root (x : Plug k o f (.lam b)) (y : Plug k o a u) :
    ∃ v, Act k (.join f a) v ∧ Plug k o v (b.subst (single u)) := by
  cases f with
  | slot i =>
    cases x with
    | put =>
      rw [held]
      exact ⟨_,.take,putPad y k⟩
  | later => exact ⟨_,.drop,putDrop x u⟩
  | join =>
    obtain ⟨_,_,e,_⟩ := putJoin x
    cases e

theorem follows (s : Plug k o t u) (z : Beta u p v) :
    ∃ w, Act k t w ∧ Plug k o w v := by
  induction t generalizing u p v o with
  | slot =>
    cases s with
    | keep => cases z
    | put => exact (Silent.firstFinal _ z).elim
  | later t ih =>
    obtain ⟨_,rfl,y⟩ := putLater s
    cases z with
    | body r =>
      obtain ⟨_,a,b⟩ := ih y r
      exact ⟨_,.later a,.under b⟩
  | join f a x y =>
    obtain ⟨_,_,rfl,l,r⟩ := putJoin s
    cases z with
    | root => exact root l r
    | fn z =>
      obtain ⟨_,a,b⟩ := x l z
      exact ⟨_,.fn a,.fn b r⟩
    | arg z =>
      obtain ⟨_,a,b⟩ := y r z
      exact ⟨_,.arg a,.fn l b⟩

theorem remains (q : Good k h t d) (s : Plug k o t u) (z : Steps j u v) :
    ∃ w e, Good k h w e ∧ Plug k o w v := by
  induction z generalizing t d with
  | nil => exact ⟨_,_,q,s⟩
  | cons b _ ih =>
    obtain ⟨_,a,p⟩ := follows s b
    obtain ⟨⟨_,_,g⟩,_⟩ := forward q a
    exact ih g p

end FrontierResearch.Reserve
