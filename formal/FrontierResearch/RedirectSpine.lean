import FrontierResearch.TailEta

namespace FrontierResearch.Redirect
open Ty

/-- Keep every quantifier and the entire result after k arrows.
Only the k intervening domains may differ. -/
inductive Aligned : Nat → Ty → Ty → Prop where
  | done : Aligned 0 a a
  | arr : Aligned k a b → Aligned (k+1) (.arr u a) (.arr v b)
  | all : Aligned (k+1) a b → Aligned (k+1) (.all a) (.all b)

theorem Aligned.refl (a : Ty) (l : k ≤ a.rightLen) : Aligned k a a := by
  induction a generalizing k with
  | atom | ref => cases k with
    | zero => exact .done
    | succ k => simp [rightLen] at l
  | arr _ _ _ ih => cases k with
    | zero => exact .done
    | succ k => exact .arr (ih (Nat.le_of_succ_le_succ l))
  | all _ ih => cases k with
    | zero => exact .done
    | succ k => exact .all (ih l)

theorem Aligned.symm (h : Aligned k a b) : Aligned k b a := by
  induction h with
  | done => exact .done
  | arr _ ih => exact .arr ih
  | all _ ih => exact .all ih

theorem Aligned.trans (h : Aligned k a b) (g : Aligned k b c) : Aligned k a c := by
  induction h generalizing c with
  | done => exact g
  | arr _ ih => cases g with | arr z => exact .arr (ih z)
  | all _ ih => cases g with | all z => exact .all (ih z)

theorem Aligned.openBoth (h : Aligned k a b) :
    Aligned k (openAt u d a) (openAt u d b) := by
  induction h generalizing d with
  | done => exact .done
  | arr _ ih => exact .arr ih
  | all _ ih => exact .all (ih (d := d+1))

/-- Below k arrows the binder is out of reach. No condition on u. -/
theorem openOne (a : Ty) (l : k ≤ a.rightLen) (cost : a.level d ≤ k) :
    Aligned k a (openAt u d a) := by
  induction a generalizing k d with
  | atom | ref =>
    have z : k = 0 := Nat.eq_zero_of_le_zero l
    subst k
    rw [noHit _ _ (Nat.eq_zero_of_le_zero cost)]
    exact .done
  | arr a b _ ih =>
    cases k with
    | zero =>
      rw [noHit _ _ (Nat.eq_zero_of_le_zero cost)]
      exact .done
    | succ k =>
      simp only [level,forkCost] at cost
      exact .arr (ih (Nat.le_of_succ_le_succ l) (by split at cost <;> omega))
  | all b ih =>
    cases k with
    | zero =>
      rw [noHit _ _ (Nat.eq_zero_of_le_zero cost)]
      exact .done
    | succ k => exact .all (ih (d := d+1) l cost)

/-- Strip only the prefix before the first arrow. -/
def strip : Ty → Ty
  | .all a => strip a
  | a => a

theorem Aligned.stripped (h : Aligned k a b) : Aligned k (strip a) (strip b) := by
  induction h with
  | done => exact .done
  | arr s => exact .arr s
  | all _ ih => exact ih

theorem toArrow (h : Opens n a b j) (le : n ≤ m) (l : m ≤ a.rightLen) :
    Aligned m (strip a) (strip b) := by
  induction h with
  | nil => exact (Aligned.refl _ l).stripped
  | @step u b _ _ cost _ _ _ ih =>
    exact (openOne b (u := u) l (Nat.le_trans cost le)).stripped.trans (ih (Nat.le_trans l (lenOpen b)))

theorem results (o : Opens n t (.arr a r) i) (p : Opens n t (.arr b s) j)
    (le : n ≤ k+1) (l : k+1 ≤ t.rightLen) : Aligned k r s := by
  have h : Aligned (k+1) (.arr a r) (.arr b s) := (toArrow o le l).symm.trans (toArrow p le l)
  cases h with | arr z => exact z

/-- Imitate inner openings with the same replacements. The domains
need not agree, so the costs may differ. Trim certifies the other cost. -/
theorem mirror (o : Opens n a b j) (h : Aligned (k+1) a a') (t : Trim n a') :
    ∃ b', Opens n a' b' j ∧ Aligned (k+1) b b' := by
  induction o generalizing a' with
  | nil => exact ⟨_,.nil,h⟩
  | @step u _ _ _ _ cu tu _ ih =>
    cases h with
    | all z =>
      obtain ⟨_,q,e⟩ := ih (z.openBoth (u := u) (d := 0)) (t.2.openAt cu tu)
      exact ⟨_,.step t.1.2 cu tu q,e⟩

theorem replay (o : Opens n a b j) (p : Deriv n Γ t a) : Deriv n Γ t b := by
  induction o with
  | nil => exact p
  | step l c _ _ ih => exact ih (.inst p l c)

theorem finish (g : Closes n Γ a b j) (p : Deriv n Γ t a) : Deriv n Γ t b := by
  induction g with
  | nil => exact p
  | step f _ _ ih => exact .gen f ih

end FrontierResearch.Redirect
