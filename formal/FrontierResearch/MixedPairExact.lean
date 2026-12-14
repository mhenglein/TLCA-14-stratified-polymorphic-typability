import FrontierResearch.MixedPairUpper

namespace FrontierResearch.MixedPair
open Term Ty Span Overlap Word Shell

/-- The first-input length equations for r x, r z and x y,
including each supplier's lower bound on length. -/
def Lengths (c a b e : Nat) :=
  ∃ r x z y : Nat, c+1 ≤ r ∧ a+1 ≤ x ∧ b+1 ≤ z ∧ e+1 ≤ y ∧
    r = x+(c+1) ∧ r = z+(c+1) ∧ x = y+(a+1)

theorem lengths (c a b e : Nat) : Lengths c a b e := by
  let y := max (b+1) (e+1)
  let x := y+(a+1)
  exact ⟨x+(c+1),x,x,y,by unfold x y; omega,by unfold x; omega,
    by unfold x y; omega,by unfold y; omega,rfl,rfl,rfl⟩

/-- The first two entries always pass. Adding x y forces equality,
even though all the length equations stay consistent. -/
theorem exact (pos : 1 ≤ n) (lc : n ≤ c+1) (la : n ≤ a+1) (le : n ≤ e+1) (b) :
    Lengths c a b e ∧ Typable n (listTerm (row c a b e) pair) ∧
    (Typable n (listTerm (row c a b e) triple) ↔ a = b) := by
  refine ⟨lengths ..,unused pos ..,necessary lc la le,?_⟩
  rintro rfl
  exact same pos ..

theorem orderTwo :
    Typable 2 (listTerm (row 1 1 2 1) pair) ∧
    ¬ Typable 2 (listTerm (row 1 1 2 1) triple) ∧
    Typable 2 (listTerm (row 1 1 1 1) triple) := by
  have v := MixedPair.exact (n := 2) (c := 1) (a := 1) (e := 1)
    (by decide) (by decide) (by decide) (by decide) 2
  exact ⟨v.2.1, fun d => (by decide : 1 ≠ 2) (v.2.2.mp d),same (by decide) ..⟩

end FrontierResearch.MixedPair
