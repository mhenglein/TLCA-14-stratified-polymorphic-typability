import FrontierResearch.ReserveAction

namespace FrontierResearch.Reserve
open Span Span.Tree Reveal Term Shell

theorem putJoin (s : Plug k o (.join f a) t) :
    ∃ u v, t = .app u v ∧ Plug k o f u ∧ Plug k o a v := by
  cases s with
  | keep => exact ⟨_,_,rfl,.keep,.keep⟩
  | fn x y => exact ⟨_,_,rfl,x,y⟩

theorem putLater (s : Plug k o (.later f) t) :
    ∃ u, t = .lam u ∧ Plug k (o+1) f u := by
  cases s with
  | keep => exact ⟨_,rfl,.keep⟩
  | under p => exact ⟨_,rfl,p⟩

theorem ascend (s : Plug k o t u) (e : ∀ i, ρ (i + o) = i + p) :
    Plug k p t (u.ren ρ) := by
  induction s generalizing p ρ with
  | keep => rw [move _ _ _ _ e]; exact .keep
  | put => rw [firstRen]; exact .put
  | fn _ _ x y => exact .fn (x e) (y e)
  | under _ ih =>
    apply Plug.under
    apply ih
    intro i
    rw [← Nat.add_assoc,← Nat.add_assoc,liftIndex,e]

theorem descend (s : Plug k p t u) (e : ∀ i, ρ (i + o) = i + p) :
    ∃ w, u = w.ren ρ ∧ Plug k o t w := by
  induction s generalizing o ρ with
  | keep => exact ⟨_,(move _ _ _ _ e).symm,.keep⟩
  | put => exact ⟨_,(firstRen _ _).symm,.put⟩
  | fn _ _ x y =>
    obtain ⟨_,rfl,f⟩ := x e
    obtain ⟨_,rfl,a⟩ := y e
    exact ⟨_,rfl,.fn f a⟩
  | under _ ih =>
    obtain ⟨_,rfl,f⟩ := ih (o := o+1) (ρ := liftIndex ρ) (by
      intro i
      rw [← Nat.add_assoc,← Nat.add_assoc,liftIndex,e])
    exact ⟨_,rfl,.under f⟩

theorem putPad (s : Plug k o t u) (j) : Plug k o (pad j t) (hold j u) := by
  induction j with
  | zero => exact s
  | succ j ih =>
    exact .under (ascend ih (ρ := Nat.succ) (fun _ => rfl))

theorem putDrop (s : Plug k o (.later f) (.lam b)) (u) :
    Plug k o f (b.subst (single u)) := by
  obtain ⟨_,e,h⟩ := putLater s
  cases e
  obtain ⟨w,e',q⟩ := descend h (ρ := Nat.succ) (o := o) (fun _ => rfl)
  change _ = w.shift at e'
  rw [e',eraseArgument]
  exact q

end FrontierResearch.Reserve
