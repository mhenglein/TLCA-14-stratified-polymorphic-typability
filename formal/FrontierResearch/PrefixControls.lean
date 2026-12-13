import FrontierResearch.PrefixStep
import FrontierResearch.RedirectSharp

namespace FrontierResearch.Prefix
open Term Redirect

def two (i : Nat) (x y : Term) := (Term.var i).app x |>.app y
def three (i : Nat) (x y z : Term) := (two i x y).app z

/-- The source is under a and the target under b in the body
(λa.p a f) (λb.p I I I). Keep the links to p and f. Replace a
by the new free slot, also used for the third input. -/
def sample (r : Term) :=
  Term.lam (.app (.lam (.app (.lam (two 1 (.var 0) (.var 2))) (.lam r))) (first 2))

theorem across :
    Prefix.Step 2 1 (sample (three 1 ident ident ident))
      (sample (three 1 (.var 3) (.var 2) (.var 3))) := by
  apply Move.body
  refine Move.root (j := 1) (k := 1) (by decide) (Nat.le_refl 3)
    (.fn (.body (.here (.more .one)))) ?_
  exact .arg (.body (.here (.more (.more .one))))

/-- The same occurrence can supply its own prefix. At one no trailing
place is required. At two an additional input becomes free. -/
theorem overlap :
    Prefix.Step 2 1 (.app (.lam (three 0 ident dup ident)) (first 2))
      (.app (.lam (three 0 ident dup (.var 1))) (first 2)) ∧
    Prefix.Step 1 1 (.app (.lam (two 0 ident dup)) (first 1))
      (.app (.lam (two 0 ident dup)) (first 1)) := by
  constructor
  · exact .root (k := 1) (by decide) (Nat.le_refl 3)
      (.fn (.here (.more .one))) (.here (.more (.more .one)))
  · exact .root (k := 0) (by decide) (Nat.le_refl 2) (.here (.more .one)) (.here (.more .one))

end FrontierResearch.Prefix
