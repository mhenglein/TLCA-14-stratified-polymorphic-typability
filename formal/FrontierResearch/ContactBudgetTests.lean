import FrontierResearch.ContactBudget
import FrontierResearch.ContactCertTests

namespace FrontierResearch.Contact.Trial

theorem forkFront :
    explore (expand 2) 1 [fork [0,1]] = .unknown ∧
    explore (expand 2) 2 [fork [0,1]] = .no ∧
    explore (expand 2) 4 [fork [0]] = .yes ∧
    explore (expand 2) 4 [fork [1]] = .yes := by decide

/-- A large exponent need not be evaluated to test an early win. -/
theorem delayed :
    Budget.more ⟨0,1,10^10⟩ 9 = true ∧
    Budget.more ⟨0,0,10^10⟩ 1 = false ∧
    Budget.more ⟨0,1,0⟩ 1 = true ∧ Budget.more ⟨0,1,0⟩ 2 = false := by decide

end FrontierResearch.Contact.Trial
