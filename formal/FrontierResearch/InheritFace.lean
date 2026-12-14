import FrontierResearch.DomainChainControls

namespace FrontierResearch.Inherit
open Ty Term Uniform

/-- Retain all leading quantifiers when projecting to a domain.
Vacuous ones may arise and need not be deleted. -/
theorem levelLE (a : Ty) (d : Nat) : a.face.level d ≤ a.level d := by
  induction a generalizing d with
  | atom | ref => exact Nat.le_refl _
  | arr a b => simp only [face,level,forkCost]; split <;> omega
  | all a ih => exact ih (d+1)

theorem length (l : 0 < left a) : left a.face + 1 = left a := by
  induction a with
  | atom | ref => exact (Nat.lt_irrefl _ l).elim
  | arr => rfl
  | all a ih => exact ih l

theorem openFace (l : 0 < left a) : (openAt u d a).face = openAt u d a.face := by
  induction a generalizing d with
  | atom | ref => exact (Nat.lt_irrefl _ l).elim
  | arr => rfl
  | all a ih => exact congrArg Ty.all (ih (d := d+1) l)

/-- Perform the same quantifier rules on a new lookup. -/
theorem project (h : Deriv n Γ (.var i) b) (e : Γ[i]? = some a) (l : 0 < left a) :
    Deriv n [a.face] (.var 0) b.face := by
  generalize eq : Term.var i = t at h
  induction h with
  | var f => cases eq; rw [e] at f; cases f; exact .var rfl
  | lam | app => cases eq
  | @gen x _ _ b fr _ ih =>
    have g : Clean (.fresh x) [a.face] :=
      List.forall_mem_cons.mpr ⟨faceOk (fr _ (List.mem_of_getElem? e)),by simp⟩
    rw [face,faceClose]
    exact .gen g (ih e eq)
  | @inst _ _ b u v le c ih =>
    cases eq
    have p : 0 < left b := Nat.lt_of_lt_of_le l (grows (b := .all b) v e)
    rw [openFace p]
    exact .inst (ih e rfl) (Nat.le_trans (levelLE b 0) le) c

theorem twice (h : Deriv n Γ (.var i) b) (e : Γ[i]? = some a) (l : 2 ≤ left a) :
    Deriv n [a.face.face] (.var 0) b.face.face := by
  have p : 0 < left a := by omega
  have := length p
  exact project (project h e p) rfl (by omega)

end FrontierResearch.Inherit
