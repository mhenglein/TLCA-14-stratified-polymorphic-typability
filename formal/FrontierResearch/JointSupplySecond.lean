import FrontierResearch.JointSupplyRows

namespace FrontierResearch.JointSupply.Balance
open MixedLower MixedClose

theorem quiet {r : Nat → Nat} (pos : 2 ≤ n) (l : LongEnough n r) (j) :
    Span.Quiet (graph (JointSupply.data n r [trialGraph j j j,probeGraph])
      (3+JointSupply.count [trialGraph j j j,probeGraph])) := by
  apply together (by omega) (seedRows l False) (seedRows l True) _
    (first pos l j) (second l)
  intro i
  simp only [slotsAt]
  split
  · exact same _
  · exact ⟨rfl,fun _ _ => Iff.rfl⟩

/-- The shared trial without X Y passes regardless of the arities.
With X Y all activated equations still hold. Only the requirement
closure distinguishes equal and unequal arities. -/
theorem conflictOnly {r : Nat → Nat} (p) (l : LongEnough (p+2) r) :
    let j := p+1
    let es := [trialGraph j j j,probeGraph]
    let x := JointSupply.data (p+2) r es
    Contact.Local.decideTerm (p+2) (original 3 r [trial j j j]) = true ∧
    Span.Quiet (graph x (3+JointSupply.count es)) ∧
    (Unique x ↔ r 0 = r 1) := by
  let t := compileTrial p (d := p+1) (e := p+1) (by omega) (by omega)
  have q := quiet (by omega) l (p+1)
  refine ⟨?_,q,?_⟩
  · rw [agreement (n := p+2) (.cons t .nil) (by omega) l,← pass_iff (by omega) l]
    exact ⟨_,seedRows l False,by
      rw [List.forall_mem_singleton]
      exact ⟨_,first (by omega) l _⟩⟩
  · have a := agreement (n := p+2) (.cons t (.cons (compileProbe p) .nil)) (by omega : 2 ≤ p+2) l
    exact (and_iff_right q).symm.trans (a.symm.trans (conflictExtra p l))

end FrontierResearch.JointSupply.Balance
