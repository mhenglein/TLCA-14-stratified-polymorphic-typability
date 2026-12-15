import FrontierResearch.CopiesGraph

namespace FrontierResearch.Copies
open Ty Term Overlay

def triangle : List (Fin 3 × Fin 3) := [(0,1),(1,2),(0,2)]
def tetrahedron : List (Fin 4 × Fin 4) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

theorem triangleColourable : ThreeColourable triangle :=
  ⟨id,by simp [triangle]⟩

theorem tetrahedronImpossible : ¬ ThreeColourable tetrahedron := by
  rintro ⟨c,h⟩
  simp [tetrahedron] at h
  have clash : ∀ a b c d : Fin 3,
      ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by decide
  exact clash _ _ _ _ h

theorem triangleYes (high : 3 ≤ n) : Typable n (graphTerm n triangle) :=
  (graphExact n high _).mpr triangleColourable

theorem tetrahedronNo (high : 3 ≤ n) : ¬ Typable n (graphTerm n tetrahedron) :=
  mt (graphExact n high _).mp tetrahedronImpossible

theorem loopNo (high : 3 ≤ n) :
    ¬ Typable n (graphTerm (m := 1) n [(0,0)]) := by
  simp [graphExact n high,ThreeColourable]

theorem noVerticesYes (high : 3 ≤ n) :
    Typable n (graphTerm (m := 0) n []) :=
  (graphExact n high _).mpr ⟨Fin.elim0, by simp⟩

theorem repeatedYes (high : 3 ≤ n) :
    Typable n (graphTerm (m := 2) n [(0,1),(1,0),(0,1)]) := by
  apply (graphExact n high _).mpr
  exact ⟨fun i => i.castSucc, by simp⟩

theorem repeatedFlagNo (high : 3 ≤ k+1) :
    ¬ Typable (k+1) (program (m := 1) k [.require 0 0,.exclude 0 0]) := by
  rw [exactClauses high]
  rintro ⟨v,h⟩
  simp [Satisfies,Holds] at h

end FrontierResearch.Copies
