import FrontierResearch.UniversalExact
import FrontierResearch.SquareExact

namespace FrontierResearch.Universal
open Term Ty ManyCalls Difference Hide

/-- The empty list puts no condition on a translated entry. It
still asks for an arrow at the original receiver. -/
theorem emptyList (pos : 2 ≤ n) (v : Nat × Nat → Term) :
    Joint n receiver [] v := by
  have c : Closed bottom := Nat.zero_lt_one
  have a : Joint n ident [] (fun _ => ident) :=
    ⟨[],bottom,bottom,by simp [Clean],.lam c (.var rfl),by simp⟩
  obtain ⟨Γ,x,b,cl,f,_⟩ := build pos a
  exact ⟨Γ,x,b,cl,f,by simp⟩

theorem emptyControl (pos : 2 ≤ n) (v : Nat × Nat → Term) :
    Joint n receiver [] (fun e => item n (.app dup dup) (v e)) ∧
    ¬ Joint n (.app dup dup) [] v := by
  refine ⟨emptyList pos _,?_⟩
  rintro ⟨Γ,x,b,c,d,_⟩
  exact noLoop n ⟨Γ,_,c,d⟩

def row (n m k : Nat) (e : Nat × Nat) :=
  item n (probe m k) (entry m e)

theorem signed (pos : 2 ≤ n) (p : Fits m g) :
    Joint n receiver g (row n m k) ↔ k+2 ≤ n ∨ Difference.Quiet g := by
  by_cases z : g = []
  · subst g
    exact iff_of_true (emptyList pos _) (.inr (Balanced.quiet ⟨id,by simp⟩))
  exact (exact pos z).trans (jointIff (by omega) p)

/-- The receiver term is fixed before both the order and the size
bound. The entries can all be closed normal forms. -/
theorem unbounded (pos : 2 ≤ n) (b : Nat) :
    ∃ v : Nat × Nat → Term,
      (∀ e ∈ cycle b, Scoped 0 (v e) ∧ Final (v e)) ∧
      ¬ Joint n receiver (cycle b) v ∧
      ∀ g : Graph, g ⊆ cycle b → g.length ≤ b → Joint n receiver g v := by
  let k := n-1
  have lo : ¬ k+2 ≤ n := by unfold k; omega
  refine ⟨row n (b+1) k,?_,?_,?_⟩
  · intro e he
    obtain ⟨c,f⟩ := ManyCalls.receiver (b+1) k
    obtain ⟨u,w⟩ := tableForm (atEdge (fitsCycle b) he)
    exact preserved c u f w
  · intro j
    exact impossible b (((signed pos (fitsCycle b)).mp j).resolve_left lo).balanced
  · intro g sub lt
    exact (signed pos (fun e hi => fitsCycle b e (sub hi))).mpr (.inr (opening sub lt).quiet)

/-- The single-entry problem for the same receiver already contains
arbitrary open terms via the earlier normal-form map. -/
def code (n : Nat) (t : Term) := item n (payload t) ident

theorem image (n : Nat) (t : Term) : Scoped 0 (code n t) ∧ Final (code n t) :=
  preserved (payloadForm t).1 Nat.zero_lt_one (payloadForm t).2.1 (.lam .var)

theorem universal (pos : 2 ≤ n) (t : Term) :
    Typable n (.app receiver (code n t)) ↔ Typable n t :=
  (application pos).trans (Square.ready pos)

theorem controls (pos : 2 ≤ n) :
    Typable n (.app receiver (code n (.var 4))) ∧
    ¬ Typable n (.app receiver (code n (.app dup dup))) ∧
    (Joint n receiver triangle (row n 3 2) ↔ 4 ≤ n) := by
  have fit : Fits 3 triangle := by
    intro e h
    simp [triangle] at h
    rcases h with rfl | rfl | rfl <;> decide
  have v : Typable n (.var 4) :=
    ⟨leavesEnv 5,bottom,leavesClean _,.var rfl⟩
  have z : 1 ≤ n := by omega
  exact ⟨(universal pos _).mpr v,fun d => noLoop _ ((universal pos _).mp d),
    (signed pos fit).trans ((Difference.criterion z fit).symm.trans (shortcut z))⟩

end FrontierResearch.Universal
