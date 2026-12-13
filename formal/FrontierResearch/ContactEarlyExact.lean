import FrontierResearch.ContactEarly
import FrontierResearch.ContactClashProof
import FrontierResearch.ContactEarlyBarriers
import FrontierResearch.ContactCutExact

namespace FrontierResearch.Contact.Early

theorem sound (a : refute n k t = true) : ¬ Typable n t := by
  induction k generalizing t with
  | zero =>
    rw [refute,Bool.or_eq_true] at a
    exact a.elim Clash.sound barrierSound
  | succ k ih =>
    rw [refute,Bool.or_eq_true,Bool.or_eq_true] at a
    rcases a with ((c|b)|q)
    · exact Clash.sound c
    · exact barrierSound b
    cases e : step t with
    | none => simp [e] at q
    | some u =>
      obtain ⟨_,v⟩ := contracts e
      exact fun h => ih (by simpa only [e] using q) (h.step v)

/-- This implication needs no cutoff. -/
theorem never (pos : 1 ≤ n) (a : refute n k t = true) (j : Nat) :
    Walk.detect n j t = false := by
  rw [← Bool.not_eq_true]
  exact fun h => sound a (May.sound pos (Walk.successful h))

theorem exactVerdict (pos : 1 ≤ n) (t : Term) : verdict n t = true ↔ Typable n t := by
  unfold verdict
  split
  · rename_i a
    simp [sound a]
  · exact Walk.tightVerdictExact pos _

theorem agrees (pos : 1 ≤ n) (t : Term) : verdict n t = Walk.verdict n t := by
  apply Bool.eq_iff_iff.mpr
  rw [exactVerdict pos, Walk.verdictExact pos]

end FrontierResearch.Contact.Early
