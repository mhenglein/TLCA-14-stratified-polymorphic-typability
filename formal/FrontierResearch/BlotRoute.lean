import FrontierResearch.BlotFree

namespace FrontierResearch.Blot
open Term Redirect

/-- A single closed term a starts every call at binding i. -/
def Same (a : Term) (i : Nat) : Term → Prop
  | .var _ => True
  | .lam t => Same a (i+1) t
  | .app f u => (f = .var i → u = a) ∧ Same a i f ∧ Same a i u

theorem isolated (c : Scoped i t) : Same a i t := by
  induction t generalizing i with
  | var => trivial
  | lam _ ih => exact ih c
  | app f u l r =>
    refine ⟨?_,l c.1,r c.2⟩
    rintro rfl
    exact (Nat.lt_irrefl _ c.1).elim

theorem bound (h : Thin (i+1) t (.var i)) : t = .var i := by
  cases h with
  | var => rfl
  | hole l => omega

theorem taken (b : Take 1 i ρ s v) (h : Thin (i+1) t s) (q : Same a i t)
    (c : Scoped 0 a) (l : ∀ j, i+1 ≤ j → 1 ≤ ρ j) : Thin 1 a v := by
  induction b generalizing t with
  | here =>
    cases h with
    | app f x =>
      rw [q.1 (bound f)] at x
      have u := x.up l
      rwa [c.keepRen (by simp)] at u
  | fn _ ih => cases h with | app f _ => exact ih f q.2.1 l
  | arg _ ih => cases h with | app _ x => exact ih x q.2.2 l
  | body _ ih =>
    cases h with
    | lam u =>
      apply ih u q
      intro j le
      cases j with
      | zero => omega
      | succ j => exact l j (by omega)

theorem changedCall (b : Call i k s) (h : Thin (i+1) t s) (q : Same a i t)
    (r : Thin (i+1) a v) (l : i+1 ≤ y) : Thin (i+1) t (feed i y v k) := by
  induction b generalizing t with
  | one =>
    cases h with
    | app f x =>
      have e := q.1 (bound f)
      rw [e]
      exact .app f r
  | more _ ih =>
    cases h with
    | app f _ => exact .app (ih f q.2.1) (.hole l)

theorem placed (b : Put k i y v s u) (h : Thin (i+1) t s) (q : Same a i t)
    (c : Scoped 0 a) (r : Thin (i+1) a v) (l : i+1 ≤ y) : Thin (i+1) t u := by
  induction b generalizing t with
  | here d => exact changedCall d h q r l
  | fn _ ih => cases h with | app f x => exact .app (ih f q.2.1 r l) x
  | arg _ ih => cases h with | app f x => exact .app f (ih x q.2.2 r l)
  | body _ ih =>
    cases h with
    | lam d =>
      have e := r.up (ρ := Nat.succ) (fun _ v => Nat.succ_le_succ v)
      rw [c.keepRen (by simp)] at e
      exact .lam (ih d q e (Nat.succ_le_succ l))

/-- Under the common first input even removing the guard on supplier
arity or on the number of arguments would not expose a new obstruction. -/
theorem repeatBody (b : Take 1 0 id s v) (p : Put k 0 1 v s u)
    (h : Thin 1 t s) (q : Same a 0 t) (c : Scoped 0 a) : Thin 1 t u :=
  placed p h q c (taken b h q c (fun _ e => e)) (Nat.le_refl _)

theorem routed (b : Route u v s r) (h : Thin 1 t s) (q : Same a 0 t) :
    Thin 1 a u ∧ (Thin 1 a v → Thin 1 t r) := by
  induction b generalizing t with
  | atCall =>
    cases h with
    | app f x =>
      have e := q.1 (bound f)
      rw [e] at x ⊢
      exact ⟨x,fun d => .app f d⟩
  | left _ ih =>
    cases h with
    | app f x =>
      obtain ⟨u,j⟩ := ih f q.2.1
      exact ⟨u,fun d => .app (j d) x⟩
  | right _ ih =>
    cases h with
    | app f x =>
      obtain ⟨u,j⟩ := ih x q.2.2
      exact ⟨u,fun d => .app f (j d)⟩

theorem swapped (b : Exchange s u) (h : Thin 1 t s) (q : Same a 0 t) : Thin 1 t u := by
  induction b generalizing t with
  | both l r =>
    cases h with
    | app f x =>
      obtain ⟨u,w⟩ := routed l f q.2.1
      obtain ⟨v,z⟩ := routed r x q.2.2
      exact .app (w v) (z u)
  | left _ ih => cases h with | app f x => exact .app (ih f q.2.1) x
  | right _ ih => cases h with | app f x => exact .app f (ih x q.2.2)

end FrontierResearch.Blot
