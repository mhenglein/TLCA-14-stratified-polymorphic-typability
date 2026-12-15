import FrontierResearch.SmallCallsSupply

namespace FrontierResearch.SmallCalls
open Term Ty Shell Relay Only

/-- When a call leaves one unused parameter, inspect its final
abstraction first. Restore the generalizations after the call. -/
theorem result {v : Fin j → Term} (h : Insert k i ρ Γ Δ) (e : j ≤ k) (r : k ≤ j+1)
    (le : k+2 ≤ n) (c : Clean (.scope 0) Δ)
    (body : ∀ ⦃a q⦄, Reduced n Γ u a q → Deriv n Δ t a)
    (args : ∀ l, ∃ b, Deriv n Δ (v l) b)
    (p : Reduced n Γ (hold (k-j) u) a q) :
    Deriv n Δ (feed j (.app (.var i) t) v) a := by
  rcases (show k-j = 0 ∨ k-j = 1 by omega) with z | z
  · rw [z,hold] at p
    have s := supply h.here e le c (body p) args
    rwa [z,waitFor] at s
  · rw [z,hold,hold] at p
    obtain ⟨_,_,_,_,d,o,g,_⟩ := p.decompose
    cases d with
    | lam cx _ f =>
      cases o
      have w := body (Overlap.remove f)
      have s := supply h.here e le c w args
      rw [z] at s
      exact h.finish g (skipCall s (by omega) (w.closed c) cx)

/-- Replace every exposed call by a use of the same selector.
In particular, calls in ignored arguments share that selector. -/
theorem restore (p : Inline k i ρ t u) (le : k+2 ≤ n) (h : Insert k i ρ Γ Δ)
    (c : Clean (.scope 0) Γ) (b : Clean (.scope 0) Δ)
    (d : Reduced n Γ u a q) : Deriv n Δ t a := by
  induction p generalizing Γ Δ a q with
  | var ne =>
    obtain ⟨_,_,_,_,s,o,g,_⟩ := d.decompose
    cases s with
    | var f => exact h.finish g (Redirect.replay o (.var (h.keep _ ne _ f)))
  | lam _ ih =>
    obtain ⟨_,_,_,_,s,o,g,_⟩ := d.decompose
    cases s with
    | lam x _ f =>
      exact h.finish g (Redirect.replay o (.lam x (ih h.under
        (List.forall_mem_cons.mpr ⟨x,c⟩) (List.forall_mem_cons.mpr ⟨x,b⟩) f)))
  | app _ _ l r =>
    obtain ⟨_,_,_,_,s,o,g,_⟩ := d.decompose
    cases s with
    | app f v => exact h.finish g (Redirect.replay o (.app (l h c b f) (r h c b v)))
  | hit e r _ _ f arg =>
    obtain ⟨⟨_,s⟩,args⟩ := peel d c e
    refine result h e r le b (fun {_ _} w => f h c b w) ?_ s
    intro l
    obtain ⟨_,_,v⟩ := args l
    exact ⟨_,arg l h c b v⟩

end FrontierResearch.SmallCalls
