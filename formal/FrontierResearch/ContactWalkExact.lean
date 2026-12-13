import FrontierResearch.ContactWalk
import FrontierResearch.ContactClock
import FrontierResearch.ContactExact

namespace FrontierResearch.Contact.Walk

theorem successful (h : run n k q s = true) : Finishes n q s := by
  induction k generalizing q s with
  | zero => contradiction
  | succ k ih =>
    rw [run.eq_def,Bool.and_eq_true] at h
    obtain ⟨g,a⟩ := h
    cases q with
    | cons j t =>
      cases e : enter (early n s) (late n s) t s j with
      | none => simp [e] at a
      | some y =>
        obtain ⟨r,b⟩ := y
        exact .enter (.refl _) (lotSize _ _) (lotSize _ _) (entered.mp e)
          (ih (by simpa only [e] using a))
    | nil =>
      cases e : pick s with
      | none =>
        apply Finishes.done (resting (readySafe g) ?_)
        rintro ⟨m,t,u,p,c⟩
        exact silent e p c
      | some y =>
        obtain ⟨m,t,u⟩ := y
        simp only [e,List.any_eq_true] at a
        obtain ⟨b,w,z⟩ := a
        obtain ⟨p,c⟩ := selected e
        obtain ⟨_,v⟩ := actionSound c w
        exact .contact p c (lotSize _ _) v (ih z)

/-- A single fixed schedule is enough. Only the forward implication
from a response to its place in the finite list is needed here. -/
theorem eventual (h : Within n d q s) : ∃ k, ∀ l ≥ k, run n l q s = true := by
  induction d generalizing q s with
  | zero =>
    obtain ⟨k,g⟩ := safeReady h.1
    cases q with
    | cons j t => exact (h.2 (.job j t) (.refl _)).elim
    | nil =>
      cases e : pick s with
      | some y =>
        obtain ⟨m,t,u⟩ := y
        exact (h.2 (.event m t u) (selected e)).elim
      | none =>
        refine ⟨k+1,fun l w => ?_⟩
        cases l with
        | zero => omega
        | succ l => simp [run,e,g (l+1) (by omega)]
  | succ d ih =>
    obtain ⟨k,g⟩ := safeReady h.1
    cases q with
    | cons j t =>
      obtain ⟨r,b,v,a⟩ := h.2 (.job j t) (List.Perm.refl _)
      obtain ⟨m,f⟩ := ih a
      refine ⟨max m k+1,fun l w => ?_⟩
      cases l with
      | zero => omega
      | succ l =>
        rw [run,Bool.and_eq_true]
        exact ⟨g _ (by omega),by simp only [entered.mpr v]; exact f l (by omega)⟩
    | nil =>
      cases e : pick s with
      | none =>
        refine ⟨k+1,fun l w => ?_⟩
        cases l with
        | zero => omega
        | succ l => simp [run,e,g (l+1) (by omega)]
      | some y =>
        obtain ⟨m,t,u⟩ := y
        obtain ⟨r,b,⟨_,p,rfl⟩,a⟩ := h.2 (.event m t u) (selected e)
        obtain ⟨j,f⟩ := ih a
        refine ⟨max j k+1,fun l w => ?_⟩
        cases l with
        | zero => omega
        | succ l =>
          rw [run,Bool.and_eq_true]
          refine ⟨g _ (by omega),?_⟩
          simp only [e,List.any_eq_true]
          exact ⟨b,actionComplete (selected e).2 p,f l (by omega)⟩

/-- Uniform in the order and valid on arbitrary open terms. -/
theorem detectExact (pos : 1 ≤ n) (t : Term) :
    (∃ k, detect n k t = true) ↔ Typable n t := by
  constructor
  · rintro ⟨_,p⟩
    exact May.sound pos (successful p)
  · intro h
    obtain ⟨_,a⟩ := Against.live (strategy pos h)
    obtain ⟨k,w⟩ := eventual a
    exact ⟨k,w k (Nat.le_refl _)⟩

theorem stable (pos : 1 ≤ n) (t : Term) :
    (∃ k, ∀ l ≥ k, detect n l t = true) ↔ Typable n t := by
  constructor
  · rintro ⟨k,h⟩
    exact (detectExact pos t).mp ⟨k,h k (Nat.le_refl _)⟩
  · intro h
    obtain ⟨_,a⟩ := Against.live (strategy pos h)
    exact eventual a

end FrontierResearch.Contact.Walk
