import FrontierResearch.ContactAddressCut
import FrontierResearch.ContactCertExact

namespace FrontierResearch.Contact.Local
open Walk Trial Timing

/-- No charge for the queue here. After launch, one additional inspection
is needed for the final quiet board. -/
theorem addressExact (pos : 1 ≤ n) (t : Term) :
    (∃ s, launch n t = some s ∧ Hit (expand n) (addressBound n t s + 1) ([],s)) ↔
      Typable n t := by
  constructor
  · rintro ⟨_,r,a⟩
    exact May.sound pos (back r a.finishes)
  · intro h
    obtain ⟨s,v,r,p,g,w⟩ := compressed pos h
    have bound := Cut.boardCost w s
    rw [(prices r).2] at bound
    exact ⟨s,r,fromRun (contacts pos _ (Nat.lt_succ_of_le bound) p g).1⟩

theorem addressControls :
    let i := Term.lam (.var 0)
    let d := Term.lam (.app (.var 0) (.var 0))
    let test := fun n t => (launch n t).map fun s =>
      (bill (callMarks n) (sendMarks n) t,marks n s)
    test 1 (.var 4) = some (0,0) ∧ test 1 i = some (1,1) ∧
    test 2 (.app i i) = some (7,5) ∧ test 2 (.app d d) = some (17,11) ∧
    test 3 (.app i i) = some (21,15) := by decide

end FrontierResearch.Contact.Local
