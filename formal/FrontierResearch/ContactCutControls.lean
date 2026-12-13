import FrontierResearch.ContactCutExact
import FrontierResearch.BatchOmega

namespace FrontierResearch.Contact.Walk

theorem ordinaryYes (pos : 1 ≤ n) : verdict n (.app ident ident) = true :=
  (verdictExact pos _).mpr (redex _)

theorem projectionTest (pos : 1 ≤ n) (m : Nat) :
    verdict n (.app dup (first m)) = true ↔ m+2 ≤ n :=
  (verdictExact pos _).trans (projectionOrder m n)

theorem orderTwoNo : verdict 2 (.app dup (first 1)) = false := by
  rw [← Bool.not_eq_true,projectionTest (by decide)]
  decide

theorem loopNo (pos : 1 ≤ n) : verdict n (.app dup dup) = false := by
  rw [← Bool.not_eq_true,verdictExact pos]
  exact Batch.Omega.cannotType n

/-- The earlier unbounded retry-until-true loop could never reject. -/
theorem loopNeverSucceeds (pos : 1 ≤ n) (k : Nat) :
    detect n k (.app dup dup) = false :=
  (rejection pos _).mp (loopNo pos) k

theorem discardedLoopNo (pos : 1 ≤ n) :
    verdict n (.app ident.discard (.app dup dup)) = false := by
  rw [← Bool.not_eq_true,verdictExact pos]
  exact fun h => Batch.Omega.cannotType n h.argument

end FrontierResearch.Contact.Walk
