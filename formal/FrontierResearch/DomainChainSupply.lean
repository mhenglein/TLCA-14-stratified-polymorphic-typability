import FrontierResearch.DomainChainLink

namespace FrontierResearch.DomainChain
open Ty Term Uniform Third

/-- Bound all occurrences of the atom at the end of the domain path. -/
def Within (n : Nat) (a : Ty) := ∀ x, tip x a → depth x a ≤ n

theorem Within.back (w : Within n (.all (a.close y 0))) (c : Closed a)
    (v : live n (a.close y 0)) : Within n a := by
  intro x t
  by_cases h : x = y
  · subst x
    have g := (of_decide_eq_true v).2
    rw [levelClose c] at g
    exact g
  have g := w x ((tipClose a).mpr ⟨t,h⟩)
  rw [depth,depthClose a h] at g
  exact g

theorem below (t : tip x a) (b : Ty) : depth x a + 1 ≤ depth x (.arr a b) := by
  have := tipOccurs t
  rw [depth,forkCost]
  split <;> omega

/-- Peel the final generalizations. The parameter has a free terminal
atom with a global bound, and all successive domains are fixed. -/
theorem supply (v : Reduced n Γ (.lam t) a q) (c : Clean (.scope 0) Γ)
    (l : Link n a) (h : ¬ Stuck n a) (w : Within n a) :
    ∃ b r p x, Reduced n (b :: Γ) t r p ∧ Closed b ∧ tip x b ∧
      depth x b + 1 ≤ n ∧ (∀ i, Fixed n i b) := by
  generalize eq : Term.lam t = u at v
  induction v with
  | var | app => cases eq
  | lam cl _ f =>
    cases eq
    rcases tipOr cl with e | ⟨x,z⟩
    · exact (h (.inr e)).elim
    exact ⟨_,_,_,x,f,cl,z,Nat.le_trans (below z _) (w _ z),allFixed l z⟩
  | gen _ v f ih =>
    exact ih c l.back (fun e => h (closeStuck e)) (w.back (f.forget.closed c) v) eq
  | inst f => cases eq; exact (noOpenLambda f).elim

theorem changeBody (v : Reduced n Γ (.lam t) a q) (c : Clean (.scope 0) Γ)
    (l : Link n a) (h : ¬ Stuck n a) (s : Exchange t u) :
    Deriv n Γ (.lam u) a := by
  generalize eq : Term.lam t = r at v
  induction v with
  | var | app => cases eq
  | lam cl _ f =>
    cases eq
    rcases tipOr cl with e | ⟨_,z⟩
    · exact (h (.inr e)).elim
    have k := (zero _).mp (allFixed l z 0)
    exact .lam cl (s.keep f.forget (by simp [Clean,cl]; exact c) rfl k)
  | gen fresh _ _ ih =>
    exact .gen fresh (ih c l.back (fun e => h (closeStuck e)) eq)
  | inst f => cases eq; exact (noOpenLambda f).elim

end FrontierResearch.DomainChain
