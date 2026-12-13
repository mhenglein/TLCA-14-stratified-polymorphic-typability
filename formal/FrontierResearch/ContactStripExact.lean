import FrontierResearch.ContactStrip
import FrontierResearch.LinearHead

namespace FrontierResearch.Contact.Early

/-- Keep the surrounding context fixed while simplifying either child. -/
theorem stripIn (t : Term) (n : Nat) (C : Term → Term)
    (lift : ∀ {u v}, LinearStep u v → LinearStep (C u) (C v)) :
    Typable n (C t) ↔ Typable n (C (strip t)) := by
  induction t generalizing C with
  | var => rfl
  | lam t ih => exact ih (fun u => C (.lam u)) fun p => lift (.body p)
  | app f u l r =>
    refine (l (fun v => C (.app v u)) (fun p => lift (.fn p))).trans ?_
    refine (r (fun v => C (.app (strip f) v)) (fun p => lift (.arg p))).trans ?_
    simp only [strip]
    split
    · rename_i e
      rw [e]
      exact (lift (.root .head)).exactOrder n
    · rfl

theorem stripExact (n : Nat) (t : Term) : Typable n t ↔ Typable n (strip t) :=
  stripIn t n id fun p => p

theorem stripTests :
    let i := Term.lam (.var 0)
    let d := Term.lam (.app (.var 0) (.var 0))
    let o := Term.app d d
    strip (.lam (.app (.app i i) (.var 3))) = .lam (.var 3) ∧
    strip (.app (.app i (.app i d)) d) = o ∧
    strip (.app (.lam (.var 1)) (.app i o)) = .app (.lam (.var 1)) o := by decide

end FrontierResearch.Contact.Early
