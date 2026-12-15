import FrontierResearch.CopiesBalance

namespace FrontierResearch.Copies
open Ty Term Overlay

/-- A property of one shared identity. It constrains *every* bare-arrow
use, including the uncalibrated uses in the edge tests. -/
def Jump (k : Nat) (t : Ty) : Prop :=
  ∀ ⦃a b j⦄, Opens (k+1) t (.arr a b) j → a.rightLen = k ∧ k+1 ≤ b.rightLen

theorem atomNoHit (e : ends x a) : ¬ Hit i a := by
  induction a generalizing i with
  | atom => exact id
  | ref => contradiction
  | arr _ _ _ ih | all _ ih => exact ih e

theorem endsTogether (g : Closes n Γ (.arr a b) t j) (e : ends x a)
    (d : Deriv n (a::Γ) (.var 0) b) : EvenEnds t := by
  obtain ⟨f,l⟩ := (Feed.bound .start d (a := a) rfl).2 x e
  refine (evenGen g ⟨l,fun i => iff_of_false (atomNoHit e) (atomNoHit f)⟩ ?_).1
  intro y
  exact ⟨fun v => (uniqueEnd v e).symm ▸ f,fun v => (uniqueEnd v f).symm ▸ e⟩

/-- A change in length at one sufficiently long input forces a strict,
fixed change of side of the k/k+1 boundary at every use of the slot. -/
theorem identityJump (d : Reduced (k+1) Γ ident t q)
    (o : Opens (k+1) t (.arr a b) j) (l : k ≤ a.rightLen) :
    a.rightLen = b.rightLen ∨ Jump k t := by
  obtain ⟨x,y,_,_,cl,_,g,r⟩ := readLam d
  rcases terminal cl with h | ⟨z,h⟩
  · obtain ⟨i,p⟩ := closedInside g h
    have e := (closedHead g).1
    have w : 0 < t.rightLen := by omega
    have ab := openedInside o i w
    have xy := (Feed.bound .start r.forget (a := x) rfl).1
    have lg : k+1 ≤ t.rightLen := by omega
    have rb := Grow.fixed o lg
    rw [rightLen] at rb
    by_cases eq : a.rightLen = b.rightLen
    · exact .inl eq
    right
    have lo : x.rightLen ≤ k := by
      apply Classical.byContradiction
      intro h
      have := longVar r.forget (a := x) rfl (by omega)
      omega
    intro u v r open'
    have := openedInside open' i w
    have rv := Grow.fixed open' lg
    rw [rightLen] at rv
    constructor <;> omega
  · exact .inl (evenUse (endsTogether g h r.forget) o).1

end FrontierResearch.Copies
