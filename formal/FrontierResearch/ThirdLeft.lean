import FrontierResearch.HeadBalance

namespace FrontierResearch.Third
open Ty Term Uniform Relay

/-- Leftmost leaf bound on the path followed so far. -/
def inside (d : Nat) : Ty → Prop
  | .atom _ => False
  | .ref i => i < d
  | .all b => inside (d+1) b
  | .arr a _ => inside d a

theorem tipOr (c : a.ok (.scope d)) : inside d a ∨ ∃ x, tip x a := by
  induction a generalizing d with
  | atom => exact .inr ⟨_,rfl⟩
  | ref => exact .inl c
  | all _ ih => exact ih c
  | arr _ _ ih _ => exact ih c.1

theorem closeInside (h : inside d a) : inside d (a.close x j) := by
  induction a generalizing d j with
  | atom => contradiction
  | ref => exact h
  | all _ ih => exact ih h
  | arr _ _ ih _ => exact ih h

theorem openInside (h : inside d a) (le : d ≤ j) :
    inside d (openAt u j a) ∧ left (openAt u j a) = left a := by
  induction a generalizing d j with
  | atom => contradiction
  | ref i =>
    have ne := Nat.ne_of_gt (Nat.lt_of_lt_of_le (show i < d from h) le)
    rw [openAt,if_neg ne]
    exact ⟨h,rfl⟩
  | all _ ih => exact ih h (Nat.succ_le_succ le)
  | arr _ _ ih _ => exact ⟨(ih h le).1,congrArg Nat.succ (ih h le).2⟩

theorem deepLeft (a : Ty) (le : a.level d ≤ left a) :
    left (openAt u d a) = left a := by
  induction a generalizing d with
  | atom => rfl
  | ref i =>
    simp [level,left] at le
    simp [openAt,le]
  | all _ ih => exact ih le
  | arr _ _ ih _ =>
    apply congrArg Nat.succ
    apply ih
    simp only [level,forkCost,left] at le
    split at le <;> omega

/-- Skip the leading quantifiers. The binding must be internal to
the first domain, not one we can open at the top. -/
def locked : Ty → Prop
  | .all b => locked b
  | .arr a _ => inside 0 a
  | _ => False

theorem closeLocked (z : locked a) : locked (a.close x d) := by
  induction a generalizing d with
  | atom | ref => contradiction
  | all _ ih => exact ih z
  | arr _ _ => exact closeInside z

theorem openLocked (z : locked a) : locked (openAt u d a) ∧ left (openAt u d a) = left a := by
  induction a generalizing d with
  | atom | ref => contradiction
  | all _ ih => exact ih z
  | arr a _ =>
    obtain ⟨w,e⟩ := openInside (a := a) (u := u) (d := 0) z (Nat.zero_le d)
    exact ⟨w,congrArg Nat.succ e⟩

def Stuck (n : Nat) (a : Ty) := n ≤ left a ∨ locked a

theorem closeStuck (h : Stuck n a) : Stuck n (.all (a.close x 0)) := by
  rcases h with le | z
  · exact .inl (by rw [left,leftClose]; exact le)
  · exact .inr (closeLocked z)

theorem leftFixed (s : Stuck n a) (o : Opens n a b k) : left b = left a := by
  induction o with
  | nil => rfl
  | @step u b _ _ cost _ _ _ ih =>
    rcases s with le | z
    · have e := deepLeft b (u := u) (Nat.le_trans cost le)
      exact (ih (.inl (by rw [e]; exact le))).trans e
    · obtain ⟨w,e⟩ := openLocked (a := b) (u := u) (d := 0) z
      exact (ih (.inr w)).trans e

theorem freeLeft (body : Reduced n (a :: Γ) (.app (.var 0) (.var 0)) b q) :
    ¬ Stuck n a := by
  intro h
  obtain ⟨_,_,_,_,s,_,_,_⟩ := body.decompose
  cases s with
  | app f t =>
    have z := grows t.forget (a := a) rfl
    obtain ⟨_,_,_,_,u,m,r,_⟩ := f.decompose
    cases u with
    | var e =>
      cases r
      have y := Option.some.inj (show some a = _ from e)
      subst_vars
      have v := leftFixed h m
      rw [left] at v
      omega

end FrontierResearch.Third
