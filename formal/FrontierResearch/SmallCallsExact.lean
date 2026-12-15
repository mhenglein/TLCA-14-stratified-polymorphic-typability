import FrontierResearch.SmallCallsRestore

namespace FrontierResearch.SmallCalls
open Term Ty Shell Relay Only

theorem anywhere (k n : Nat) (Γ : List Ty) : Deriv n Γ (first k) (selector k) := by
  have h := (projectionType k n).move (ρ := id) (Δ := Γ) (by simp [Clean])
    (fun i w e => by simp at e)
  rwa [firstRen] at h

theorem backward (p : Inline k 0 Nat.pred t u) (le : k+2 ≤ n) :
    Converts n u (.app (.lam t) (first k)) := by
  intro Γ a q d c
  have w := restore p le (base Γ k) c (List.forall_mem_cons.mpr ⟨selectorClosed k,c⟩) d
  exact ⟨_,.app (.lam (selectorClosed k) w) (anywhere k n Γ),.refl _⟩

/-- Contextual equivalence for a short projection at every guarded
occurrence. No restriction on surrounding terms or open variables. -/
theorem exact (p : Inline k 0 Nat.pred t u) (le : k+2 ≤ n) :
    SameAt n (.app (.lam t) (first k)) u := by
  have h : Converts n (.app (.lam t) (first k)) u := by
    intro Γ a q d _
    exact ⟨_,d.forget,forward p⟩
  exact fun c => ⟨h.use c,(backward p le).use c⟩

end FrontierResearch.SmallCalls
