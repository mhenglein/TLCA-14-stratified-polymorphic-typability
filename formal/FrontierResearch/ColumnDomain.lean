import FrontierResearch.Joint

namespace FrontierResearch.Column
open Ty Term

/-- The (r+1)st input after ignoring quantifiers. The relation looks
through binders without mistaking a bound reference for a free name. -/
inductive Slot (a : Ty) : Nat → Ty → Prop where
  | hit : Slot a 0 (.arr a b)
  | skip : Slot a r b → Slot a (r+1) (.arr d b)
  | box : Slot a r b → Slot a r (.all b)

theorem Slot.fresh (p : Slot a r t) (h : t.ok (.fresh x)) : a.ok (.fresh x) := by
  induction p with
  | hit => exact h.1
  | skip _ ih => exact ih h.2
  | box _ ih => exact ih h

theorem Slot.bind (p : Slot a r t) (h : a.ok (.fresh x)) : Slot a r (t.close x d) := by
  induction p generalizing d with
  | hit => rw [close, noClose h]; exact .hit
  | skip _ ih => exact .skip ih
  | box _ ih => exact .box ih

theorem Slot.unbind (p : Slot a r t) (h : Closed a) : Slot a r (openAt u d t) := by
  induction p generalizing d with
  | hit => rw [openAt,(unchanged (weaken h (Nat.zero_le d)) (u := u)).1]; exact .hit
  | skip _ ih => exact .skip ih
  | box _ ih => exact .box ih

theorem absent {a : Ty} (h : depth x a = 0) : a.ok (.fresh x) := by
  induction a with
  | atom y =>
    change x ≠ y
    intro e
    simp [depth,e] at h
  | ref => trivial
  | all _ ih => exact ih h
  | arr _ _ l r =>
    simp only [depth,forkCost] at h
    split at h <;> first | exact ⟨l (by omega),r (by omega)⟩ | omega

/-- At a selector with k inputs after the one returned, every name
of its selected domain occurs below at least k+1 arrows. -/
def Fixed (n r : Nat) (t : Ty) :=
  ∃ a, Closed a ∧ Slot a r t ∧ ∀ x, depth x t ≤ n → a.ok (.fresh x)

theorem Fixed.gen (h : Fixed n r t) (c : Closed t) (cost : live n (t.close x 0)) :
    Fixed n r (.all (t.close x 0)) := by
  obtain ⟨a,ca,p,z⟩ := h
  have le := (of_decide_eq_true cost).2
  rw [levelClose c] at le
  refine ⟨a,ca,.box (p.bind (z x le)),fun y d => ?_⟩
  by_cases e : y = x
  · exact e.symm ▸ z x le
  · rw [depth,depthClose _ e] at d
    exact z y d

theorem rigid (h : Reduced n Γ (wrap r (first k)) t q) (c : Clean (.scope 0) Γ)
    (le : n ≤ k+1) : Fixed n r t := by
  generalize e : wrap r (first k) = u at h
  induction h generalizing r with
  | var | app => cases r <;> cases e
  | @lam a _ _ b _ ca _ body ih =>
    cases r with
    | zero =>
      cases e
      refine ⟨a,ca,.hit,fun x d => absent ?_⟩
      apply Classical.byContradiction
      intro nz
      have v := (delaySpec 0 k).carries body.forget rfl (x := x) nz
      simp only [depth,forkCost] at d
      split at d <;> omega
    | succ r =>
      cases e
      obtain ⟨y,cy,p,z⟩ := ih (by simp [Clean,ca]; exact c) (r := r) rfl
      refine ⟨y,cy,.skip p,fun x d => z x ?_⟩
      simp only [depth,forkCost] at d
      split at d <;> omega
  | gen _ cost d ih => exact (ih c e).gen (d.forget.closed c) cost
  | inst d =>
    rw [← e] at d
    cases r <;> exact (Uniform.noOpenLambda d).elim

end FrontierResearch.Column
