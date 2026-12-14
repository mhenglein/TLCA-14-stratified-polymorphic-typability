import FrontierResearch.SmallCallsStep
import FrontierResearch.OverlapDomain

namespace FrontierResearch.SmallCalls
open Term Ty Shell Relay Only

/-- Restore a final block of quantifier rules after erasing a call.
The body may itself have ended in a generalization. -/
theorem restoreOpen (p : Reduced n Γ t a q) (c : Clean (.scope 0) Γ)
    (o : Opens n a b j) : ∃ r, Reduced n Γ t b r := by
  induction o generalizing q with
  | nil => exact ⟨_,p⟩
  | step l v m _ ih =>
    obtain ⟨_,d⟩ := p.elim c l v m
    exact ih d

theorem restoreClose (p : Reduced n Γ t a q) (g : Closes n Γ a b j) :
    ∃ r, Reduced n Γ t b r := by
  induction g with
  | nil => exact ⟨_,p⟩
  | step f l _ ih =>
    obtain ⟨_,d⟩ := ih
    exact ⟨_,.gen f l d⟩

/-- One ignored input. Keep the argument derivation separately. -/
theorem drop (p : Reduced n Γ (.app t.discard u) a q) (c : Clean (.scope 0) Γ) :
    (∃ r, Reduced n Γ t a r) ∧ (∃ b r, Reduced n Γ u b r) := by
  obtain ⟨_,_,_,_,h,o,g,_⟩ := p.decompose
  cases h with
  | app f v =>
    obtain ⟨_,_,_,_,s,x,y,_⟩ := f.decompose
    cases s with
    | lam _ _ b =>
      cases x
      cases y
      obtain ⟨_,d⟩ := restoreOpen (Overlap.remove b) c o
      exact ⟨restoreClose d g,_,_,v⟩

/-- All ignored inputs, with no restriction on the first argument
or the types in the open environment. -/
theorem peel {v : Fin j → Term} (p : Reduced n Γ (feed j (hold k t) v) a q)
    (c : Clean (.scope 0) Γ) (e : j ≤ k) :
    (∃ r, Reduced n Γ (hold (k-j) t) a r) ∧
    (∀ l, ∃ b r, Reduced n Γ (v l) b r) := by
  induction j generalizing a q with
  | zero => exact ⟨⟨_,p⟩, fun l => Fin.elim0 l⟩
  | succ j ih =>
    rw [feed] at p
    obtain ⟨_,_,_,_,h,o,g,_⟩ := p.decompose
    cases h with
    | app f w =>
      obtain ⟨⟨_,s⟩,args⟩ := ih f (by omega)
      rw [show k-j = k-(j+1)+1 by omega, hold] at s
      obtain ⟨_,z⟩ := restoreOpen (.app s w) c o
      obtain ⟨_,d⟩ := restoreClose z g
      refine ⟨(drop d c).1,?_⟩
      intro l
      cases l using Fin.lastCases with
      | last => exact ⟨_,_,w⟩
      | cast i => exact args i

end FrontierResearch.SmallCalls
