import FrontierResearch.ContactCheck
import FrontierResearch.ContactStripExact
import FrontierResearch.ContactAcceptExact
import FrontierResearch.ContactClashProof
import FrontierResearch.ContactEarlyBarriers
import FrontierResearch.ContactLocalExact

namespace FrontierResearch.Contact

theorem classifyExact (pos : 1 ≤ n) (t : Term) :
    (classify n t).yes = true ↔ Typable n t := by
  unfold classify
  split
  · rename_i h
    split <;> exact iff_of_true rfl (Early.acceptSound pos h)
  split
  · rename_i h; exact iff_of_false (by decide) (Clash.sound h)
  split
  · rename_i h; exact iff_of_false (by decide) (Early.barrierSound h)
  split
  · rename_i h
    refine iff_of_false (by decide) ?_
    intro a
    cases e : Early.step t with
    | none => simp [e] at h
    | some u =>
      obtain ⟨_,p⟩ := Early.contracts e
      simp only [e,Option.any_some,Bool.or_eq_true] at h
      exact h.elim (fun r => Clash.sound r (a.step p)) (fun r => Early.barrierSound r (a.step p))
  rw [← Local.exactDecision pos]
  split <;> simp_all [Reason.yes]

theorem decideExact (pos : 1 ≤ n) (t : Term) :
    decideTerm n t = true ↔ Typable n t :=
  (classifyExact pos _).trans (Early.stripExact n t).symm

theorem shortcuts :
    let i := Term.lam (.var 0)
    let d := Term.lam (.app (.var 0) (.var 0))
    let p := Term.lam (.lam (.var 1))
    explain 2 (.app i i) = .normal ∧
    explain 2 (.app d i) = .sharing ∧
    explain 1 (.app d i) = .threshold ∧
    explain 2 (.app d p) = .threshold ∧
    explain 3 (.app d p) = .sharing ∧
    explain 2 (.app (.app i (.app i d)) d) = .clash ∧
    explain 2 (.app (.lam i) (.app d d)) = .clash := by decide

end FrontierResearch.Contact
