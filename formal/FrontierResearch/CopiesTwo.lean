import FrontierResearch.CopiesGraph

namespace FrontierResearch.Copies
open Ty Term Overlay

theorem hitDepth (h : Hit d t) : t.rightLen < t.level d := by
  induction t generalizing d with
  | atom => contradiction
  | ref i => simp [level,rightLen,show d = i from h]
  | all _ ih => exact ih h
  | arr a b _ ih =>
    have := ih h
    simp only [level,forkCost,rightLen]
    split <;> omega

theorem outerDepth {t : Ty} (l : 0 < t.rightLen) (z : Hit (d + t.leading) t.input) :
    t.input.rightLen + 2 ≤ t.level d := by
  induction t generalizing d with
  | ref | atom => contradiction
  | all a ih =>
    apply ih (d := d+1) l
    rw [Nat.add_right_comm]
    exact z
  | arr a b =>
    have := hitDepth (t := a) (d := d) z
    simp only [level,input,forkCost]
    split <;> omega

theorem movementCost (g : Trim n t) (l : 0 < t.rightLen) (z : Moves t) :
    t.input.rightLen + 2 ≤ n := by
  induction t with
  | atom | ref => contradiction
  | arr =>
    obtain ⟨i,le,_⟩ := z
    exact False.elim (Nat.not_lt_zero i le)
  | all a ih =>
    obtain ⟨i,le,h⟩ := z
    change i < a.leading+1 at le
    by_cases x : i = a.leading
    · subst i
      exact Nat.le_trans (outerDepth (t := a) (d := 0) l (by rw [Nat.zero_add]; exact h)) g.1.2
    · exact ih g.2 l ⟨i,by omega,h⟩

theorem allInner (small : k+1 ≤ 2) {cs : List (Clause (Fin m))}
    (h : Typable (k+1) (program k cs)) : Satisfies (fun _ => false) cs := by
  obtain ⟨p,z,h⟩ := readChoices h
  have e : (fun _ : Fin m => false) = flags p := by
    funext i
    symm
    apply (flagFalse _ _).mpr
    apply Classical.byContradiction
    intro g
    obtain ⟨tr,c⟩ := z i
    have := movementCost tr c.head (c.vary g)
    have := c.domain
    omega
  rwa [e]

/-- The *same translation* at two rejects every nonempty vertex set,
including a graph with no edges. This is not a complexity result at two. -/
theorem graphTwo (pos : 0 < m) (es : List (Fin m × Fin m)) :
    ¬ Typable 2 (graphTerm 2 es) := by
  intro h
  have x := allInner (k := 1) (by decide) (cs := compile es) h
  have v := (splitGraph _ es).mp x |>.1 ⟨0,pos⟩
  simp [vertex,Satisfies,Holds] at v

theorem twoFails :
    ThreeColourable (m := 1) [] ∧ ¬ Typable 2 (graphTerm (m := 1) 2 []) :=
  ⟨⟨fun _ => 0,by simp⟩,graphTwo (by decide) []⟩

end FrontierResearch.Copies
