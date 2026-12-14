import FrontierResearch.JointSupplyShortDelay
import FrontierResearch.JointSupplySecond

namespace FrontierResearch.JointSupply

/-- Choose the graph solely by the number of applications to x. -/
def trialChoice (n j : Nat) : Expr 3 :=
  if j+2 ≤ n then Short.remaining j else trialGraph j j j

theorem trialAgreement {r : Nat → Nat} (j) (pos : 2 ≤ n)
    (l : ∀ i, i < 3 → n ≤ r i+1) :
    Contact.Local.decideTerm n (original 3 r [trial j j j,probe]) = true ↔
    test n r [trialChoice n j,probeGraph] := by
  rw [trialChoice]
  split
  next le =>
    exact Short.listAgreement (.cons (.cons (Short.trialStep le) .nil) (.cons .nil .nil))
      (.cons (Short.compiled _ j) (.cons (compileProbe _) .nil)) pos l
  next lt =>
    exact agreement (n := n)
      (.cons (compileLong (n-2) (by omega : n-2+1 ≤ j) (by omega) (by omega))
        (.cons (compileProbe _) .nil)) pos l

/-- No lower bound on a slot arity in terms of j. In particular the
parameter may receive more arguments than any of the outer suppliers. -/
theorem allLengths {r : Nat → Nat} (j) (pos : 2 ≤ n)
    (l : ∀ i, i < 3 → n ≤ r i+1) :
    Contact.Local.decideTerm n (original 3 r [trial j j j,probe]) = true ↔
    j+2 ≤ n ∨ r 0 = r 1 := by
  constructor
  · intro h
    by_cases early : j+2 ≤ n
    · exact .inl early
    right
    obtain ⟨p,rfl⟩ : ∃ p, n=p+2 := ⟨n-2,by omega⟩
    rw [trialAgreement _ pos l,trialChoice,if_neg early,← pass_iff (by omega) l] at h
    obtain ⟨_,g,w⟩ := h
    obtain ⟨⟨_,a⟩,v⟩ := List.forall_mem_cons.mp w
    obtain ⟨_,z⟩ := (List.forall_mem_cons.mp v).1
    exact (trialNecessary g a).2 rfl (.inl (probeLong g z))
  · rintro (le|e)
    · rw [trialAgreement _ pos l,trialChoice,if_pos le]
      exact Short.residualPass j pos l
    · exact (Contact.Local.exactDecision (by omega) _).mpr
        (compatible e (by omega) (.inl rfl) (.inr rfl))

end FrontierResearch.JointSupply
