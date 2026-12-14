import FrontierResearch.JointSupplySyntax

namespace FrontierResearch.JointSupply
open Term Ty MixedLower

theorem tallOf (g : Valid n b) (h : Present b) : n ≤ b.height := by
  obtain ⟨d,k,w⟩ := h
  obtain ⟨_,_⟩ := g.room d k w
  omega

theorem after (c : Closed a) (t : Trim n a) (h : n ≤ a.rightLen)
    (o : Opens n a r j) (g : Closes n Γ r b k) :
    Link n (witness n a) (witness n b) := by
  induction o with
  | nil =>
    induction g with
    | nil => exact Link.refl _ _
    | step _ l u ih =>
      have x := u.keep c t
      exact ih.trans (close x.1 ⟨of_decide_eq_true l,x.2.1.close⟩)
  | @step u b _ _ _ cu tu _ ih =>
    have y := opening c t h cu tu
    exact y.trans (ih (scopeOpen c cu) (t.2.openAt cu tu)
      (Nat.le_trans h (lenOpen b)) g)

theorem lookup (c : Clean (.scope 0) Γ) (g : TrimEnv n Γ)
    (e : Γ[i]? = some a) (h : Present (witness n a))
    (w : Reduced n Γ (.var i) b q) : Link n (witness n a) (witness n b) := by
  obtain ⟨_,_,_,_,f,o,v,_⟩ := w.decompose
  cases f with
  | var p =>
    rw [e] at p
    cases p
    have m := List.mem_of_getElem? e
    exact after (c _ m) (g _ m) (tallOf (valid (g _ m)) h) o v

end FrontierResearch.JointSupply
