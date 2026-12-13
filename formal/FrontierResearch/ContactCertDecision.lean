import FrontierResearch.ContactBudget
import FrontierResearch.ContactCertExact

namespace FrontierResearch.Contact.Trial

theorem frontierExact (pos : 1 ≤ n) (t : Term) :
    runFront n (syntaxBudget n t) t = .yes ↔ Typable n t := by
  rw [runYes,syntaxBudget_value]
  exact hitExact pos (Nat.le_refl _)

theorem frontierLoss (pos : 1 ≤ n) (h : runFront n b t = .no) : ¬Typable n t :=
  rejectSound pos (runNo.mp h)

end FrontierResearch.Contact.Trial
