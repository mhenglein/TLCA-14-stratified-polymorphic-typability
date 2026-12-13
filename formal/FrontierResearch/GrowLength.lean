import FrontierResearch.LastSlotExact

namespace FrontierResearch.Grow
open Ty Term Redirect Relay

theorem pruneLength (a : Ty) : (prune n ρ a).rightLen = a.rightLen := by
  induction a generalizing ρ with
  | atom => rfl
  | ref i => cases e : ρ i <;> simp [prune,e,SlotVal,rightLen]
  | arr _ _ _ ih => exact congrArg Nat.succ ih
  | all b ih =>
    rw [prune]
    split
    · exact ih (ρ := liftSlots ρ)
    · exact ih (ρ := dropSlot ρ)

/-- The type itself may change when a proof is normalized. Its
number of result arrows remains fixed at each beta step. -/
theorem exposed (r : Run t v) (d : Deriv n Γ t a) (c : Clean (.scope 0) Γ) :
    arity v ≤ a.rightLen := by
  obtain ⟨_,p⟩ := r
  induction p generalizing Γ a with
  | nil =>
    obtain ⟨_,w⟩ := normalize d c
    simpa only [pruneLength] using Tail.arityLE w
  | cons b _ ih =>
    obtain ⟨_,w⟩ := normalize d c
    simpa only [pruneLength] using ih (w.contract (pruneClean c) b) (pruneClean c)

theorem equalLength (a : Aligned k p q) : p.rightLen = q.rightLen := by
  induction a with
  | done => rfl
  | arr _ ih => exact congrArg Nat.succ ih
  | all _ ih => exact ih

/-- When n arrows are already present, no legal prefix opening
can reach the leaf where the number could increase. -/
theorem fixed (o : Opens n a b j) (le : n ≤ a.rightLen) : b.rightLen = a.rightLen := by
  induction o with
  | nil => rfl
  | @step u b _ _ cost _ _ _ ih =>
    have e := equalLength (openOne b (u := u) le cost)
    exact (ih (e ▸ (show n ≤ b.rightLen from le))).trans e.symm

/-- The selected head alone is replaced by the supplied term.
Every argument keeps its original syntax and binding links. -/
inductive Head (i : Nat) (s : Term) : Nat → Term → Term → Prop where
  | one : Head i s 0 (.app (.var i) v) (.app s v)
  | more : Head i s j t u → Head i s (j+1) (.app t v) (.app u v)

theorem applyHead (a : Head i s j t u) (e : Γ[i]? = some p) (w : Core n Γ t r)
    (d : Deriv n Γ s p) (le : n+j ≤ p.rightLen) :
    Deriv n Γ u r ∧ r.rightLen+(j+1) = p.rightLen := by
  induction a generalizing r with
  | one =>
    cases w with
    | app f v =>
      obtain ⟨_,o⟩ := lookupArrow f e
      exact ⟨.app (replay o d) v.forget,fixed o le⟩
  | @more j _ _ _ _ ih =>
    cases w with
    | app f v =>
      obtain ⟨b,_,_,_,core,o,g,_⟩ := f.decompose
      cases g
      obtain ⟨w',l⟩ := ih core (by omega)
      have eq := fixed o (by omega)
      rw [rightLen] at eq
      exact ⟨.app (replay o w') v.forget,by omega⟩

end FrontierResearch.Grow
