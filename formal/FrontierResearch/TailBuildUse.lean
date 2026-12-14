import FrontierResearch.TailBuildMark

namespace FrontierResearch.TailDemand
open Ty SpineBound

theorem fixPrefix {a b : Series} (l : p < k+1)
    (v : Deriv (p+2) Γ t (form k p a)) (e : a.height = b.height)
    (u : ∀ d, a.hit d → b.hit d) (m : q ≤ p+1) (g : ∀ d, q ≤ d → b.hit d → a.hit d) :
    Deriv (p+2) Γ t (form k p b) := by
  induction q generalizing a with
  | zero =>
    rw [← Series.eqOf e (fun d => ⟨u d,g d (Nat.zero_le _)⟩)]
    exact v
  | succ q ih =>
    by_cases h : b.hit q
    · refine ih (a := a.mark q) (addMark l (by omega) v) e ?_ (by omega) ?_
      · rintro d (rfl | x)
        · exact h
        · exact u d x
      · intro d j x
        by_cases t : q = d
        · exact .inl t
        · exact .inr (g d (by omega) x)
    · refine ih v e u (by omega) ?_
      intro d j x
      have : q ≠ d := fun e => h (e.symm ▸ x)
      exact g d (by omega) x

theorem useLink (l : p < k+1) (d : Link (p+2) a b)
    (v : Deriv (p+2) Γ t (form k p a)) : Deriv (p+2) Γ t (form k p b) :=
  fixPrefix l v d.eq d.send (Nat.le_refl (p+1)) fun i g => d.back i (by omega)

end FrontierResearch.TailDemand
