import FrontierResearch.TailCheckGuard
import FrontierResearch.LateCallLimits
import FrontierResearch.LateCallControls

namespace FrontierResearch.TailClose
open Span TailDemand

theorem empty (pos : 2 ≤ n) (k : Nat) :
    test n k ([] : List (Tree 0)) ∧ Typable n (program k ([] : List (Tree 0))) := by
  have z : test n k ([] : List (Tree 0)) := .inr fun i => Fin.elim0 i
  exact ⟨z,(TailClose.exact pos).mpr z⟩

/-- At the same order and arity one missing-pair case passes
and another fails although its older graph is balanced. -/
theorem computed (pos : 2 ≤ n) (l : n ≤ k+1) :
    (¬ LateCall.Covered n k (LateCall.alone k) ∧ test n k (LateCall.alone k)) ∧
    Span.Quiet (LateCall.edges n k (Reveal.tests k)) ∧
    ¬ LateCall.Covered n k (Reveal.tests k) ∧ ¬ test n k (Reveal.tests k) := by
  obtain ⟨x,y⟩ := LateCall.unanswered pos l k
  obtain ⟨g,p,q⟩ := LateCall.missed pos l
  exact ⟨⟨x,(TailClose.exact pos).mp y⟩,g,p,fun t => q ((TailClose.exact pos).mpr t)⟩

theorem threshold (pos : 2 ≤ n) (u : 0 < q) (k) :
    test n k (LateCall.test q (LateCall.low q)) ∧
    (test n k (LateCall.test q (LateCall.v q q)) ↔ min (k+1) (q+1) < n) := by
  rw [← TailClose.exact pos,← TailClose.exact pos]
  exact (LateCall.contrast u k pos).2

end FrontierResearch.TailClose
