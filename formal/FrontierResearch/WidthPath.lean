import FrontierResearch.WidthCopy

namespace FrontierResearch.Width
open Term Hide Blot Only Distribute

/-- Move the first unused binder out to the calls, at any depth.
The reverse operation is not included. -/
inductive SpreadStep : Term → Term → Prop where
  | root : Spread t u → SpreadStep (.app (.lam t) s.discard) (.app (.lam u) s)
  | fn : SpreadStep t u → SpreadStep (.app t a) (.app u a)
  | arg : SpreadStep t u → SpreadStep (.app a t) (.app a u)
  | body : SpreadStep t u → SpreadStep (.lam t) (.lam u)

theorem SpreadStep.keep (h : SpreadStep t u) (pos : 2 ≤ n) : SameAt n t u := by
  induction h with
  | root p => exact distribute pos p _
  | fn _ ih => exact ih.app (.refl _)
  | arg _ ih => exact (SameAt.refl _).app ih
  | body _ ih => exact ih.lam

theorem SpreadStep.site (h : SpreadStep t u) : ∃ p v, Beta t p v := by
  induction h with
  | root => exact ⟨_,_,.root⟩
  | fn _ ih => obtain ⟨_,_,e⟩ := ih; exact ⟨_,_,.fn e⟩
  | arg _ ih => obtain ⟨_,_,e⟩ := ih; exact ⟨_,_,.arg e⟩
  | body _ ih => obtain ⟨_,_,e⟩ := ih; exact ⟨_,_,.body e⟩

/-- An exit allows arbitrary further sound rejection, even on the
whole result of a single forward distribution. -/
inductive Exit : Term → Term → Prop where
  | left : Exit (.app t x) t
  | right : Exit (.app f t) t
  | body : Exit (.lam t) t
  | step : Beta t p u → Exit t u
  | spread : SpreadStep t u → Exit t u

theorem Exit.keep (h : Exit t u) (pos : 2 ≤ n) (p : Typable n t) : Typable n u := by
  cases h with
  | left => exact p.function
  | right => exact p.argument
  | body => exact p.body
  | step e => exact p.step e
  | spread e => exact (e.keep pos .hole).mp p

/-- The bound b limits only the number of copied inputs in a
single move. It does not limit the target length or the history. -/
inductive Path (n b : Nat) (t : Term) : Term → Prop where
  | start : Path n b t t
  | erase : Path n b t s → Thin 0 s u → Path n b t u
  | swap : Path n b t s → SwapStep n s u → Path n b t u
  | redirect : Path n b t s → Redirect.Step n s u → Path n b t u
  | copy : Path n b t s → j < b → Prefix.Step n j s u → Path n b t u
  | exit : Path n b t s → Exit s u → Path n b t u

theorem Path.keep (h : Path n b t u) (pos : 2 ≤ n) (p : Typable n t) : Typable n u := by
  induction h with
  | start => exact p
  | erase _ e ih => exact thin (by omega) ih e
  | swap _ e ih => exact ih.swap e
  | redirect _ e ih => exact Redirect.redirect e (by omega) ih
  | copy _ _ e ih => exact Prefix.preserve (by omega) e ih
  | exit _ e ih => exact e.keep pos ih

theorem Path.widen (h : Path n b t u) (le : b ≤ c) : Path n c t u := by
  induction h with
  | start => exact .start
  | erase _ e ih => exact .erase ih e
  | swap _ e ih => exact .swap ih e
  | redirect _ e ih => exact .redirect ih e
  | copy _ l e ih => exact .copy ih (Nat.lt_of_lt_of_le l le) e
  | exit _ e ih => exact .exit ih e

theorem Path.steps (h : Path n b t s) (p : Steps m s u) : Path n b t u := by
  induction p with
  | nil => exact h
  | cons e _ ih => exact ih (.exit h (.step e))

theorem Path.inside (h : Path n b t s) (a : Inside u s) : Path n b t u := by
  induction a with
  | here => exact h
  | fn _ ih => exact ih (.exit h .left)
  | arg _ ih => exact ih (.exit h .right)
  | body _ ih => exact ih (.exit h .body)

end FrontierResearch.Width
