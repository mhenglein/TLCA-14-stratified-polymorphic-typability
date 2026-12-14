import FrontierResearch.JointSupplyShortCertificate
import FrontierResearch.Trees

namespace FrontierResearch.JointSupply.Short
open Term Shell Relay

/-- With just one delay missing the final side term reaches X. -/
def repeatX (j : Nat) := List.replicate j (Term.var 0) ++ [.var 0]
def missing (j : Nat) :=
  Term.app (.lam (.app (.var 0) (hold j (.var 1)))) (supply (repeatX j))

theorem exposed (j) : Run (missing j) (.app (.var 0) (.var 0)) := by
  apply (Run.one Beta.root).trans
  rw [subst,holdSub]
  apply (applyAll _ _).trans
  rw [repeatX,← Shell.add]
  have z := discardAll (.var 0) (List.replicate j (.var 0))
  rw [List.length_replicate] at z
  exact z.fn

theorem retained (k j n) : Typable n (.app (.lam (retain (repeatX j) (.var 0))) (first k)) := by
  have v := projectionType (n := n) k
  have c := v.closed (by simp [Clean])
  have g : Clean (.scope 0) [selector k] := List.forall_mem_cons.mpr ⟨c,by simp⟩
  have h : Inputs n [selector k] (repeatX j) (List.replicate (j+1) (selector k)) := by
    induction j with
    | zero => exact .cons (.var rfl) .nil
    | succ _ ih => exact .cons (.var rfl) ih
  exact ⟨[],_,by simp [Clean],.app (.lam c (h.keep g (.var rfl))) v⟩

/-- For every legal positive path length j+1 this would be a false
positive at order n, keeping the very same number of side terms. -/
theorem delaySharp (l : j+3 ≤ n) (a : n ≤ k+1) :
    (repeatX j).length + 2 ≤ n ∧
    Contact.Local.decideTerm n (.app (.lam (missing j)) (first k)) = false ∧
    Contact.Local.decideTerm n (.app (.lam (retain (repeatX j) (.var 0))) (first k)) = true := by
  refine ⟨by simpa [repeatX] using l,Bool.eq_false_iff.mpr ?_,
    (Contact.Local.exactDecision (by omega) _).mpr (retained k j n)⟩
  intro h
  obtain ⟨_,p⟩ := (exposed j).lam.fn (v := first k)
  have := (projectionOrder k n).mp (((Contact.Local.exactDecision (by omega) _).mp h).steps p)
  omega

end FrontierResearch.JointSupply.Short
