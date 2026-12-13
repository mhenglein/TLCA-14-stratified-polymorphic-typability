import FrontierResearch.RecallExact

namespace FrontierResearch.Recall
open Term Grow Relay Switch Hide

/-- The head refers to the outer variable, even under a second lambda. -/
theorem beneath (h : n ≤ k+1) :
    Alarm n (.lam (.app (.var 1) (.var 1))) (first k) := by
  refine ⟨0,k,0,.start (.refl _) (by rw [Redirect.arityFirst]; omega),
    .body ?_,by omega⟩
  simp only [shift,firstRen]
  have b := (Back.var (i := 1)).ignore k
  rw [Nat.zero_add] at b
  exact .here .one (returns k _) b

theorem small (f : Final s) (a : arity s < n) (b : Bound n s t d) : d < n := by
  induction b with
  | start r l =>
    obtain ⟨_,r⟩ := r
    cases r with
    | nil => omega
    | cons p _ => exact (f p).elim
  | probe _ _ _ _ ih => omega

/-- The two boundaries are attained. The alarm alone misses the loop. -/
theorem controls (pos : 2 ≤ n) (k : Nat) :
    (Visit 0 k (k+1) 0 (first k).shift (body (k+1)) ∧
      Typable n (test k (k+1))) ∧
    (Alarm (k+1) (body 0) (first k) ∧ Typable (k+2) (test k 0)) ∧
    (¬ Alarm n (body 0) dup ∧ ¬ Typable n (.app dup dup)) := by
  refine ⟨⟨visit _ _,long pos (Nat.le_refl _)⟩,
    ⟨fail (Nat.le_refl _) (by omega),higher (Nat.le_refl _) _⟩,⟨?_,noLoop n⟩⟩
  rintro ⟨_,_,_,b,_⟩
  have l := small Final.dup (show arity dup < n from Nat.lt_of_succ_le pos) b
  omega

end FrontierResearch.Recall
