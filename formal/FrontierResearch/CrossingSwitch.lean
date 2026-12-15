import FrontierResearch.CrossingEdge
import FrontierResearch.OverlayFixed

namespace FrontierResearch.Crossing
open Term Ty Overlay Hide

/-- Hold the receiver and family fixed while varying the shared projection. -/
def test (n j : Nat) (t : Term) : Family Term :=
  .join (.tip (input n j (left j))) (.tip (input n j (right t)))

theorem threshold (pos : 2 ≤ n) (le : n ≤ j+1) :
    Typable n (linked k j (.arg receiver) (test n j t)) ↔ Typable n t ∨ k+2 ≤ n := by
  by_cases lo : n ≤ k+1
  · have r := (locked (s := test n j t) (e := .arg receiver) pos le lo).same .hole
    exact r.trans ((fixed pos le).trans (or_iff_left (by omega)).symm)
  · have hi : k+2 ≤ n := by omega
    have r := (free (s := test n j t) (e := .arg receiver) pos le hi).same .hole
    exact iff_of_true (r.mpr ⟨[],_,by simp [Clean],fixedApart pos le t⟩) (.inr hi)

theorem sharp (pos : 2 ≤ n) (le : n ≤ j+1) :
    Typable n (linked k j (.arg receiver) (test n j (.app dup dup))) ↔ k+2 ≤ n := by
  rw [threshold pos le,or_iff_right (noLoop n)]

end FrontierResearch.Crossing
