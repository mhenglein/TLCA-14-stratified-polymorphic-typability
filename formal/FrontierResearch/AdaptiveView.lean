import FrontierResearch.AdaptiveGraph
import FrontierResearch.HiddenExact

namespace FrontierResearch.Adaptive
open Term Blot Column Silent

/-- At a proper address or after any one contraction report every
positive-order membership answer. -/
def Answers (t u : Term) := ∀ m, 1 ≤ m → (Typable m t ↔ Typable m u)

def Exits (s t : Term) :=
  (∀ p, p ≠ [] → ∀ a, At s p = some a → ∃ b, At t p = some b ∧ Answers a b) ∧
  (∀ p a, Beta s p a → ∃ b, Beta t p b ∧ Answers a b)

theorem always (p : Typable 1 t) (q : Typable 1 u) : Answers t u :=
  fun _ le => ⟨fun _ => monotone le q,fun _ => monotone le p⟩

theorem hit (h : Silent.Shape t u) (e : At t p = some a) :
    Inside a t ∧ ∃ b, At u p = some b ∧ Inside b u := by
  induction p generalizing t u with
  | nil =>
    simp [At] at e; subst a
    exact ⟨.here,u,by simp [At],.here⟩
  | cons s p ih =>
    cases t <;> cases u <;> cases s <;> simp only [Silent.Shape,At] at h e ⊢ <;>
      first | contradiction | skip
    · obtain ⟨a,b,e,w⟩ := ih h e; exact ⟨.body a,b,e,.body w⟩
    · obtain ⟨a,b,e,w⟩ := ih h.1 e; exact ⟨.fn a,b,e,.fn w⟩
    · obtain ⟨a,b,e,w⟩ := ih h.2 e; exact ⟨.arg a,b,e,.arg w⟩

theorem base (n : Nat) (i j : Fin h) :
    Base (.app (feed (n-1) (.var 0) (line n i).u)
      (feed (n-1) (.var 0) (line n i).v)) (pick n j.succ) := by
  have f (w : List Bool) := feedFinal (f := .var 0) Final.var rfl (n-1) w
  exact ⟨((f _).app (f _) (flat rfl _)).lam,wrapFinal (firstFinal _) _,
    (Rows.closed (line n i) j.succ).2,firstSame _ _,noFirst _ _⟩

theorem sibling (n : Nat) (i j : Fin h) : Silent.Shape (pick n i) (pick n j) := by
  rw [chain n i,chain n j]
  exact sameShape _ _ _

theorem rootResult {i : Fin h} (p : Thin 0 (line n i).fn (.lam b)) (j : Fin h)
    (e : Beta (.app (.lam b) (pick n j.succ)) a v) : Typable 1 v := by
  obtain ⟨_,r,q⟩ := liftBeta (.app p (.refl _)) e
  exact thin (Nat.le_refl _) (monotone (Nat.zero_le _) ((line n i).goodStep _ r)) q

theorem exits {i j k : Fin h}
    (e : Track (line n i).fn (pick n j.succ) (pick n k.succ) s t) : Exits s t := by
  cases e with
  | lost => exact ⟨fun _ _ _ a => ⟨_,a,fun _ _ => Iff.rfl⟩,
      fun _ _ a => ⟨_,a,fun _ _ => Iff.rfl⟩⟩
  | @live l a =>
    have w := base n i j
    have z := base n i k
    have f := normal w.left a
    have x : Typable 1 (pick n j.succ) := normalOne (Hide.normalAt w.right w.closed)
    have y : Typable 1 (pick n k.succ) := normalOne (Hide.normalAt z.right z.closed)
    constructor
    · intro p ne b v
      cases p with
      | nil => exact (ne rfl).elim
      | cons s p =>
        cases s with
        | fn => exact ⟨b,v,fun _ _ => Iff.rfl⟩
        | body => cases v
        | arg =>
          obtain ⟨u,b,v,r⟩ := hit (sibling n j.succ k.succ) (p := p) v
          exact ⟨b,v,always (x.inside u) (y.inside r)⟩
    · intro p b v
      cases v with
      | fn u => exact (f u).elim
      | arg u => exact (w.right u).elim
      | root => exact ⟨_,.root,always (rootResult a j .root) (rootResult a k .root)⟩

end FrontierResearch.Adaptive
