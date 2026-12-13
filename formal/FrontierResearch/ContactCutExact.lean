import FrontierResearch.ContactCutJobs
import FrontierResearch.ContactCutScan

namespace FrontierResearch.Contact.Walk

/-- An explicit threshold for *every* input, including open terms.
The order and the syntax size determine the budget. -/
theorem cutoffExact (pos : 1 ≤ n) (le : cutoff n t ≤ k) :
    detect n k t = true ↔ Typable n t :=
  ⟨fun ok => May.sound pos (successful ok),fun h => Cut.timed pos h le⟩

theorem verdictExact (pos : 1 ≤ n) (t : Term) :
    verdict n t = true ↔ Typable n t := by
  rw [verdictRange]
  constructor
  · rintro ⟨_,_,_,ok⟩
    exact May.sound pos (successful ok)
  · intro h
    exact ⟨cutoff n t,by unfold cutoff; omega,Nat.le_refl _,Cut.timed pos h (Nat.le_refl _)⟩

/-- A rejection excludes success at *any* budget. -/
theorem rejection (pos : 1 ≤ n) (t : Term) :
    verdict n t = false ↔ ∀ k, detect n k t = false := by
  simp only [← Bool.not_eq_true,verdictExact pos]
  constructor
  · exact fun no _ ok => no (May.sound pos (successful ok))
  · exact fun miss h => miss _ (Cut.timed pos h (Nat.le_refl _))

end FrontierResearch.Contact.Walk
