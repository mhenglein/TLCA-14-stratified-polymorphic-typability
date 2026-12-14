import FrontierResearch.SkipMatch

namespace FrontierResearch.Skip
open Span Span.Tree

/-- Both versions pass the original test. The version using y at
the end fails at every order from two through s. Using z succeeds. -/
def Contrast (k : Nat) (u : Tree 5) :=
  Span.Quiet (graph k (pair k u 1)) ∧
  ¬ Span.Quiet (expanded 5 k (.lam (collect (pair k u 1)))) ∧
  ∀ n, 2 ≤ n →
    (Typable n (program k (pair k u 1)) ↔ k+2 ≤ n) ∧ Typable n (program k (pair k u 4))

theorem contrast (p : Pass k (pair k u 1) ∧ Ready k (pair k u 4)) : Contrast k u := by
  refine ⟨p.1.quiet,?_,fun _ pos => ⟨threshold pos _ _,upper pos (.inr p.2)⟩⟩
  intro q
  have z := q 1 _ (.edge (loop k u))
  omega

theorem withDelay (pos : 0 < k) : Contrast k (.later (.slot 2)) :=
  contrast (skipped (e := 1) pos (by decide) True.intro rfl)

theorem withoutDelay (pos : 0 < k) : Contrast k (.join (.slot 3) (.slot 2)) := by
  apply contrast
  apply skipped (e := k) (Nat.le_refl _) pos _ rfl
  simp [Enough,lengthAt,result,row]; omega

/-- An ignored argument can be opened where it is ignored. -/
def freeSkip : Tree 2 := .join (.join (.slot 0) (.slot 1)) (.later (.slot 0))

theorem independent (pos : 2 ≤ n) (k) : Typable n (program k [freeSkip]) := by
  cases k with
  | zero => exact upper pos (.inl pos)
  | succ k =>
    let h (i : Fin 2) := if i = 0 then 2*(k+2) else k+2
    apply upper pos
    refine .inr ⟨h,?_,?_⟩
    · intro i
      unfold h
      split <;> omega
    · simp [freeSkip,Enough,lengthAt,result,h,marked]
      omega

end FrontierResearch.Skip
