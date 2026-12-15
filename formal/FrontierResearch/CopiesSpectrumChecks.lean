import FrontierResearch.CopiesSpectrum
import FrontierResearch.CopiesChainChecks

namespace FrontierResearch.Copies
open Ty Term Overlay

/-- The same pair of graph terms at every test order, from zero up. -/
theorem adjacentTwo (j : Nat) :
    (Typable j (threeTerm 2 triangle) ↔ 2 ≤ j) ∧
    (Typable j (threeTerm 2 tetrahedron) ↔ 3 ≤ j) ∧
    (Typable j (Hide.hide 1 (threeTerm 2 triangle)) ↔ 2 ≤ j) ∧
    (Typable j (Hide.hide 1 (threeTerm 2 tetrahedron)) ↔ 3 ≤ j) := by
  rw [threeSpectrum 2 (by decide),threeSpectrum 2 (by decide),
    shortSpectrum 2 (by decide) (by decide) triangle,
    shortSpectrum 2 (by decide) (by decide) tetrahedron]
  simp [triangleColourable,tetrahedronImpossible] <;> omega

/-- In the first test a low-order code is tested at four. In the second
a high-order code must still fail at three. -/
theorem crossingFour :
    Typable 4 (.app Universal.receiver (Universal.code 3 (threeTerm 3 tetrahedron))) ∧
    ¬ Typable 3 (.app Universal.receiver (Universal.code 3 (threeTerm 3 tetrahedron))) ∧
    Typable 4 (.app Universal.receiver (Universal.code 4 (threeTerm 4 triangle))) ∧
    ¬ Typable 3 (.app Universal.receiver (Universal.code 4 (threeTerm 4 triangle))) := by
  rw [receiverSpectrum 3 (by decide) (by decide) tetrahedron,
    receiverSpectrum 3 (by decide) (by decide) tetrahedron,
    receiverSpectrum 4 (by decide) (by decide) triangle,
    receiverSpectrum 4 (by decide) (by decide) triangle]
  simp [triangleColourable,tetrahedronImpossible]

/-- No groups, one impossible empty group, a loop and a repeated slot. -/
theorem groupOrders (j : Nat) :
    Typable 0 (hitTerm (m := 1) 1 [] [(0,0)]) ∧
    (Typable j (hitTerm (m := 0) 1 [[]] []) ↔ 3 ≤ j) ∧
    (Typable j (hitTerm (m := 1) 1 [[0,0]] [(0,0)]) ↔ 3 ≤ j) ∧
    (Typable j (hitTerm (m := 1) 1 [[0,0]] []) ↔ 2 ≤ j) := by
  refine ⟨noGroups _ _ _,?_⟩
  have hit : IndependentHit (m := 1) [[0,0]] [] := readHit (repeatedSlot (k := 1) (by decide)).1
  have fail : ¬ IndependentHit (m := 1) [[0,0]] [(0,0)] :=
    fun h => (repeatedSlot (k := 1) (by decide)).2 (buildHit (by decide) h)
  have empty : ¬ IndependentHit (m := 0) [[]] [] :=
    fun h => emptyGroup (k := 1) (by decide) (buildHit (by decide) h)
  simp [hitSpectrum (k := 1) (by decide),hit,fail,empty] <;> omega

theorem emptyVsIsolated :
    Typable 0 (threeTerm (m := 0) 2 []) ∧
    ¬ Typable 1 (threeTerm (m := 1) 2 []) ∧
    Typable 2 (threeTerm (m := 1) 2 []) := by
  refine ⟨(threeSpectrum 2 (by decide) _ _).mpr (.inl rfl),
    graphBelow (n := 2) (by decide) (by decide) [],?_⟩
  exact (threeExact 2 (by decide) _).mpr ⟨fun _ => 0,by simp⟩

end FrontierResearch.Copies
