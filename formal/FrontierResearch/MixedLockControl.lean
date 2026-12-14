import FrontierResearch.MixedLockExact

namespace FrontierResearch.MixedLock
open Term Ty Span Shell

open MixedPair

/-- At n=s=3, mark position one, strictly below the reverse threshold.
The outer quantifier really changes position zero. The quantifier
after that arrow is retained over position one. -/
def inside : Ty := .arr (stem 3) (.arr (.ref 0) (.arr bottom (stem 3)))
def outside : Ty := .arr (.ref 0) (.all inside)

theorem exampleAt :
    Trim 3 (.all outside) ∧ Deriv 3 [] (hold 1 (first 2)) (.all outside) := by
  refine ⟨by simp [Trim,level,forkCost,outside,inside,stem,Shell.arrows,bottom],?_⟩
  have p : Deriv 3 [] (first 2)
      (.arr (stem 3) (.arr (.atom 0) (.arr bottom (stem 3)))) :=
    .lam (stemClosed _) (.lam True.intro (.lam Nat.zero_lt_one (.var (i := 2) rfl)))
  have q : Deriv 3 [] (first 2) (.all inside) := .gen (x := 0) (by simp [Clean]) p
  have r : Deriv 3 [] (hold 1 (first 2)) (.arr (.atom 1) (.all inside)) :=
    .lam True.intro (q.shift (by simp [Clean]))
  exact Deriv.gen (x := 1) (by simp [Clean]) r

theorem exampleTest :
    field 0 (openAt bottom 0 outside) ≠ field 0 outside ∧
    (∀ u, field 1 (openAt u 0 outside) = field 1 outside) ∧
    ¬ Deriv 3 [] (hold 1 (first 3)) (.all outside) := by
  refine ⟨by decide,rigid (by decide) exampleAt.1 exampleAt.2,fun v => ?_⟩
  exact (by decide : 2 ≠ 3)
    (unique (by decide) (by decide) exampleAt.1 exampleAt.2 v (by decide))

end FrontierResearch.MixedLock
