import FrontierResearch.MixedCloseSound

namespace FrontierResearch.MixedClose
open Span TailClose MixedLower

theorem maxBound (s : Nat → Nat) (l : i < m) : s i ≤ maximum s m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [maximum]
    by_cases h : i = m
    · subst i
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_right _ _)

theorem Mark.origin (p : Mark x i d j) : ∃ l, l < x.m ∧ j = x.s l := by
  induction p with
  | seed h => exact ⟨_,h,rfl⟩
  | up _ _ _ _ _ _ w | down _ _ _ _ _ _ w => exact w

theorem Mark.bound (p : Mark x i d j) : j ≤ maximum x.s x.m := by
  obtain ⟨_,h,rfl⟩ := p.origin
  exact maxBound _ h

theorem Active.gapBound (u : TailClose.Inside 0 N x.rs) (z : Active x r k) :
    gap r k ≤ maximum x.s x.m+1 := by
  unfold gap
  split
  next w => exact Nat.succ_le_succ (z.2 w).bound
  · exact Nat.le_trans (u _ z.1).2.2 (Nat.succ_le_succ (Nat.zero_le _))

/-- The arity label comes from a slot. The final application of a rule
may cross the expansion bound, even for an inconsistent input. -/
theorem finite (u : TailClose.Inside 0 N x.rs) (l : x.m ≤ N) (p : Mark x i d j) :
    i < N ∧ d ≤ x.B+(maximum x.s x.m+1) ∧ j ≤ maximum x.s x.m := by
  have z := p.bound
  cases p with
  | seed g => exact ⟨by omega,Nat.zero_le _,z⟩
  | up h e _ g _ =>
    have w := Active.gapBound u ⟨h,e⟩
    exact ⟨(u _ h).2.1,by omega,z⟩
  | down h _ _ g _ => exact ⟨(u _ h).1,by omega,z⟩

theorem finiteNeed (u : TailClose.Inside 0 N x.rs) (l : x.m ≤ N) (p : Need x i d) :
    i < N ∧ d ≤ x.B+(maximum x.s x.m+1) := by
  obtain ⟨_,t⟩ := p.mark
  exact ⟨(finite u l t).1,(finite u l t).2.1⟩

end FrontierResearch.MixedClose
