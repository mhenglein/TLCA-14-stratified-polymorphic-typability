import FrontierResearch.DomainChainUse

namespace FrontierResearch.DomainChain
open Ty Term Uniform Third

/-- At self-use the type obtained on the right is exactly
the first domain of the type obtained on the left. -/
def Link (n : Nat) (a : Ty) :=
  ∀ j, j+2 < left a → Fixed n (j+2) a → Fixed n (j+1) a

theorem link (q : SelfCall i t) (d : Deriv n Γ t b) (e : Γ[i]? = some a) :
    Link n a := by
  induction d generalizing i with
  | var => cases q
  | lam _ _ ih => cases q with | under q => exact ih q e
  | app f v l r =>
    cases q with
    | left q => exact l q e
    | right q => exact r q e
    | here => exact fun j le h => atUseBack v e (atUse (k := j+1) f e le h)
  | gen _ _ ih | inst _ _ _ ih => exact ih q e

theorem Link.back (h : Link n (.all (a.close x 0))) : Link n a := by
  intro j l p
  have t : j+2 < left (.all (a.close x 0)) := by rw [left,leftClose]; exact l
  exact (closed _).mp (h j t ⟨(closed _).mpr p,by simp⟩).1

theorem leaf (h : tip x a) (l : left a = 0) (d : Nat) : a.level d = 0 := by
  induction a generalizing d with
  | atom => rfl
  | ref => contradiction
  | arr => simp [left] at l
  | all _ ih => exact ih h l _

theorem terminal (h : tip x a) (l : left a ≤ 1) (d : Nat) : a.face.level d = 0 := by
  induction a generalizing d with
  | atom => rfl
  | ref => contradiction
  | arr a _ => exact leaf (a := a) h (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ l)) d
  | all _ ih => exact ih h l _

/-- At the last arrow no quantifier can affect the domain:
its only leaf on this path is free. -/
theorem endFixed (h : tip x a) (l : left a ≤ i+1) : Fixed n i a := by
  induction a generalizing i with
  | atom | ref => trivial
  | arr _ _ ih _ =>
    cases i with
    | zero => trivial
    | succ i => exact ih h (Nat.le_of_succ_le_succ l)
  | all b ih =>
    refine ⟨ih h l,?_⟩
    rintro rfl _
    exact terminal (a := b) h l _

theorem allFixed (p : Link n (.arr a b)) (h : tip x a) (i : Nat) : Fixed n i a := by
  suffices ∀ m i, left a ≤ i+1+m → Fixed n i a from this (left a) i (by omega)
  intro m
  induction m with
  | zero => exact fun i l => endFixed h l
  | succ m ih =>
    intro j l
    by_cases z : left a ≤ j+1
    · exact endFixed h z
    exact p j (by rw [left]; omega) (ih (j+1) (by omega))

/-- At the point of self-use a free terminal atom would prevent
the increase in domain depth required by the function premise. -/
theorem noTip (q : SelfCall i t) (d : Deriv n Γ t b) (e : Γ[i]? = some a) :
    ¬ tip x a := by
  induction d generalizing i with
  | var => cases q
  | lam _ _ ih => cases q with | under q => exact ih q e
  | app f v l r =>
    cases q with
    | left q => exact l q e
    | right q => exact r q e
    | here =>
      intro h
      have g := Descent.fixed h e f
      have y := grows v e
      rw [left] at g
      omega
  | gen _ _ ih | inst _ _ _ ih => exact ih q e

end FrontierResearch.DomainChain
