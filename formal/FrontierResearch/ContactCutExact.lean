import FrontierResearch.ContactCutJobs
import FrontierResearch.ContactCutScan
import FrontierResearch.ContactTightCompare

namespace FrontierResearch.Contact.Walk

/-- The same untyped detector with the smaller syntax-dependent budget. -/
theorem tightExact (pos : 1 ≤ n) (le : tightCutoff n t ≤ k) :
    detect n k t = true ↔ Typable n t :=
  ⟨fun ok => May.sound pos (successful ok),fun h => Cut.timed pos h le⟩

theorem tightVerdictExact (pos : 1 ≤ n) (t : Term) :
    tightVerdict n t = true ↔ Typable n t := by
  rw [tightVerdict,scanExact,show 1 + (tightCutoff n t - 1) = tightCutoff n t by
    unfold tightCutoff; omega]
  constructor
  · rintro ⟨_,_,_,ok⟩
    exact May.sound pos (successful ok)
  · intro h
    exact ⟨tightCutoff n t,by unfold tightCutoff; omega,Nat.le_refl _,
      Cut.timed pos h (Nat.le_refl _)⟩

/-- An explicit threshold for *every* input, including open terms.
The order and the syntax size determine the budget. -/
theorem cutoffExact (pos : 1 ≤ n) (le : cutoff n t ≤ k) :
    detect n k t = true ↔ Typable n t :=
  tightExact pos (Nat.le_trans (Nat.le_of_lt (strictlySmaller pos _)) le)

theorem verdictExact (pos : 1 ≤ n) (t : Term) :
    verdict n t = true ↔ Typable n t := by
  rw [verdictRange]
  constructor
  · rintro ⟨_,_,_,ok⟩
    exact May.sound pos (successful ok)
  · intro h
    exact ⟨cutoff n t,by unfold cutoff; omega,Nat.le_refl _,(cutoffExact pos (Nat.le_refl _)).mpr h⟩

/-- A rejection excludes success at *any* budget. -/
theorem rejection (pos : 1 ≤ n) (t : Term) :
    verdict n t = false ↔ ∀ k, detect n k t = false := by
  simp only [← Bool.not_eq_true,verdictExact pos]
  constructor
  · exact fun no _ ok => no (May.sound pos (successful ok))
  · exact fun miss h => miss _ (Cut.timed pos h (Nat.le_refl _))

end FrontierResearch.Contact.Walk
