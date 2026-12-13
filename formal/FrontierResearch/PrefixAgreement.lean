import FrontierResearch.RedirectStep

namespace FrontierResearch.Prefix
open Ty Term Redirect

/-- A sequence of uses of a function, stopping just after the last
application. The domain types and the openings may differ at each use. -/
inductive Results (n : Nat) (p : Ty) : Nat → Ty → Prop where
  | start : Results n p 0 p
  | more : Results n p j a → Opens n a (.arr v b) i → Results n p (j+1) b

theorem record (s : Call i j t) (w : Core n Γ t r) (e : Γ[i]? = some p) :
    Results n p (j+1) r := by
  induction s generalizing r with
  | one =>
    cases w with
    | app f _ =>
      obtain ⟨_,o⟩ := lookupArrow f e
      exact .more .start o
  | more _ ih =>
    cases w with
    | app f _ =>
      obtain ⟨_,_,_,_,d,o,g,_⟩ := f.decompose
      cases g
      exact .more (ih d) o

theorem Results.keep (s : Results n p j a) (c : Closed p) (h : Trim n p) :
    Closed a ∧ Trim n a := by
  induction s with
  | start => exact ⟨c,h⟩
  | more _ o ih =>
    obtain ⟨b,t⟩ := o.keep ih.1 ih.2
    exact ⟨b.2,t.2⟩

theorem length (a : Aligned k p q) : k ≤ p.rightLen := by
  induction a with
  | done => exact Nat.zero_le _
  | arr _ ih => exact Nat.succ_le_succ ih
  | all _ ih => exact ih

/-- The two prefix instantiations here are independent. Agreement
survives because at least n arrows remain before the two calls. -/
theorem consume (h : Aligned (k+1) p q) (f : Opens n p (.arr a t) l)
    (g : Opens n q (.arr b u) m) (le : n ≤ k+1) : Aligned k t u := by
  have e : Aligned (k+1) (.arr a t) (.arr b u) :=
    (toArrow f le (length h)).symm.trans (h.stripped.trans (toArrow g le (length h.symm)))
  cases e with | arr z => exact z

theorem agree (f : Results n p j t) (g : Results n p j u)
    (le : n ≤ k+1) (l : j+k ≤ p.rightLen) : Aligned k t u := by
  induction f generalizing k u with
  | start =>
    cases g
    exact .refl _ (by omega)
  | more _ o ih =>
    cases g with
    | more q z => exact consume (ih q (k := k+1) (by omega) (by omega)) o z le

end FrontierResearch.Prefix
