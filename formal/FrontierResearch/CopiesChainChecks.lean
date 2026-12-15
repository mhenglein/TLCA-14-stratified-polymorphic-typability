import FrontierResearch.CopiesChainSize
import FrontierResearch.CopiesChainClosed
import FrontierResearch.CopiesControls

namespace FrontierResearch.Copies
open Ty Term Overlay

theorem trianglePass (pos : 2 ≤ n) : Typable n (threeTerm n triangle) :=
  (threeExact n pos _).mpr triangleColourable

theorem tetrahedronFail (pos : 2 ≤ n) : ¬ Typable n (threeTerm n tetrahedron) :=
  mt (threeExact n pos _).mp tetrahedronImpossible

theorem atTwo :
    Typable 2 (threeTerm 2 triangle) ∧ ¬ Typable 2 (threeTerm 2 tetrahedron) ∧
    Binding.size (threeTerm 2 triangle) = 360 ∧
    Binding.size (threeTerm 2 tetrahedron) = 515 := by
  refine ⟨trianglePass (by decide),tetrahedronFail (by decide),?_,?_⟩ <;>
    rw [threeSize 2 (by decide)] <;> rfl

theorem loopFail (pos : 2 ≤ n) :
    ¬ Typable n (threeTerm (m := 1) n [(0,0)]) := by
  simp [threeExact n pos,ThreeColourable]

theorem graphEmpty (pos : 2 ≤ n) :
    Typable n (threeTerm (m := 0) n []) :=
  (threeExact n pos _).mpr ⟨Fin.elim0, by simp⟩

theorem repeatedEdge (pos : 2 ≤ n) :
    Typable n (threeTerm (m := 2) n [(0,1),(1,0),(0,1)]) := by
  apply (threeExact n pos _).mpr
  exact ⟨fun i => i.castSucc, by simp⟩

theorem emptyGroup (pos : 2 ≤ k+1) :
    ¬ Typable (k+1) (hitTerm (m := 0) k [[]] []) := by
  simp [hitExact pos,IndependentHit]

theorem repeatedSlot (pos : 2 ≤ k+1) :
    Typable (k+1) (hitTerm (m := 1) k [[0,0]] []) ∧
    ¬ Typable (k+1) (hitTerm (m := 1) k [[0,0]] [(0,0)]) := by
  simp [hitExact pos,IndependentHit]
  exact ⟨fun _ => True,True.intro⟩

end FrontierResearch.Copies
