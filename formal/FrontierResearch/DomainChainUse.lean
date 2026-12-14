import FrontierResearch.FirstExact

namespace FrontierResearch.DomainChain
open Ty Term Uniform Third

/-- At depth i along successive domains the leading prefix
cannot change its own first domain. Depth zero is Ty.Locked. -/
def Fixed (n i : Nat) : Ty → Prop
  | .all b => Fixed n i b ∧ (i = 0 → b.level 0 ≤ n → b.face.level 0 = 0)
  | .arr a _ => match i with
    | 0 => True
    | j+1 => Fixed n j a
  | _ => True

theorem zero (a : Ty) : Fixed n 0 a ↔ Locked n a := by
  induction a with
  | all _ ih => simp [Fixed,Locked,ih]
  | atom | ref | arr => exact Iff.rfl

theorem closed (a : Ty) : Fixed n i (a.close x d) ↔ Fixed n i a := by
  induction a generalizing i d with
  | atom => simp only [close]; split <;> exact Iff.rfl
  | ref => exact Iff.rfl
  | arr _ _ ih _ =>
    cases i with
    | zero => exact Iff.rfl
    | succ i => exact ih (d := d) (i := i)
  | all b ih =>
    simp only [close,Fixed,ih,faceClose,innerClose _ (Nat.zero_lt_succ _)]

theorem openedBack (c : Closed u) (h : Fixed n i (openAt u d a)) : Fixed n i a := by
  induction a generalizing i d with
  | atom | ref => trivial
  | arr _ _ ih _ =>
    cases i with
    | zero => trivial
    | succ i => exact ih (i := i) (d := d) h
  | all b ih =>
    simp only [openAt,Fixed,innerOpen b (Nat.zero_lt_succ _) c,
      innerFaceOpen b (Nat.zero_lt_succ _) c] at h
    exact ⟨ih h.1,h.2⟩

/-- New openings can create new arrows at the terminal variable.
Stop strictly before that position. -/
theorem opened (c : Closed u) (e : i < left a) (h : Fixed n i a) :
    Fixed n i (openAt u d a) := by
  induction a generalizing i d with
  | atom | ref => exact (Nat.not_lt_zero _ e).elim
  | arr _ _ ih _ =>
    cases i with
    | zero => trivial
    | succ i => exact ih (Nat.lt_of_succ_lt_succ e) h
  | all b ih =>
    simp only [openAt,Fixed,innerOpen b (Nat.zero_lt_succ _) c,
      innerFaceOpen b (Nat.zero_lt_succ _) c]
    exact ⟨ih e h.1,h.2⟩

theorem atUse (p : Deriv n Γ (.var i) b) (e : Γ[i]? = some a)
    (l : k+1 < left a) (h : Fixed n (k+1) a) : Fixed n (k+1) b := by
  generalize eq : Term.var i = t at p
  induction p with
  | var f => cases eq; rw [e] at f; cases f; exact h
  | lam | app => cases eq
  | gen _ _ ih => exact ⟨(closed _).mpr (ih e eq),by simp⟩
  | inst p _ c ih =>
    cases eq
    have len := grows p e
    exact opened c (Nat.lt_of_lt_of_le l len) (ih e rfl).1

theorem atUseBack (p : Deriv n Γ (.var i) b) (e : Γ[i]? = some a)
    (h : Fixed n (k+1) b) : Fixed n (k+1) a := by
  generalize eq : Term.var i = t at p
  induction p with
  | var f => cases eq; rw [e] at f; cases f; exact h
  | lam | app => cases eq
  | gen _ _ ih => exact ih e ((closed _).mp h.1) eq
  | inst _ _ c ih => exact ih e ⟨openedBack c h,by simp⟩ eq

end FrontierResearch.DomainChain
