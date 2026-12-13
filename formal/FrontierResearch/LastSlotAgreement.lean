import FrontierResearch.PrefixAgreement

namespace FrontierResearch.LastSlot
open Ty Redirect Prefix

/-- At distance k an extra arrow rules out a leaf at precisely that
distance. An occurrence deeper in this arrow would cost at least k+2. -/
theorem openOneMore (a : Ty) (l : k+1 ≤ a.rightLen) (cost : a.level d ≤ k+1) :
    Aligned k a (openAt u d a) := by
  induction a generalizing k d with
  | atom | ref => exact (Nat.not_succ_le_zero _ l).elim
  | arr a b _ ih =>
    cases k with
    | zero =>
      have z : (Ty.arr a b).level d = 0 := by
        simp only [level,forkCost] at cost ⊢
        split at cost <;> split <;> omega
      rw [noHit _ _ z]
      exact .done
    | succ k =>
      simp only [level,forkCost] at cost
      exact .arr (ih (Nat.le_of_succ_le_succ l) (by split at cost <;> omega))
  | all b ih =>
    have h := ih (d := d+1) l cost
    cases k with
    | zero =>
      have eq : ∀ {x y}, Aligned 0 x y → x = y := by rintro _ _ ⟨⟩; rfl
      rw [openAt,← eq h]
      exact .done
    | succ k => exact .all h

theorem toArrowMore (h : Opens n a b j) (le : n ≤ m+1) (l : m+1 ≤ a.rightLen) :
    Aligned m (strip a) (strip b) := by
  induction h with
  | nil => exact (Aligned.refl _ (Nat.le_trans (Nat.le_succ _) l)).stripped
  | @step u b _ _ cost _ _ _ ih =>
    exact (openOneMore b (u := u) l (Nat.le_trans cost le)).stripped.trans
      (ih (Nat.le_trans l (lenOpen b)))

/-- Two uses of the same supplier, with independent openings even
at the last application. The extra arrow survives in the result. -/
theorem agreeMore (f : Results n p j t) (g : Results n p j u)
    (le : n ≤ k+2) (l : j+k+1 ≤ p.rightLen) : Aligned k t u := by
  cases f with
  | start =>
    cases g
    exact .refl _ (by omega)
  | more s o =>
    cases g with
    | more q z =>
      have h := Prefix.agree s q (k := k+1) (by omega) (by omega)
      have h' := Prefix.agree s q (k := k+2) (by omega) (by omega)
      have v := (toArrowMore o le (Prefix.length h')).symm.trans
        (h.stripped.trans (toArrowMore z le (Prefix.length h'.symm)))
      cases v with | arr gap => exact gap

end FrontierResearch.LastSlot
