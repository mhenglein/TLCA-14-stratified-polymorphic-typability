import FrontierResearch.TailBuildArrow

namespace FrontierResearch.TailDemand
open Ty SpineBound

theorem delayed {a : Series} {Γ : List Ty} (l : j ≤ a.height)
    (d : Γ[i]? = some (form k p (a.drop j))) :
    Deriv (p+2) Γ (delay i j) (form k p a) := by
  induction j generalizing Γ i a with
  | zero =>
    have e : a.drop 0 = a := Series.eqOf rfl (by simp [Series.drop])
    rw [e] at d
    exact .var d
  | succ j ih =>
    rw [delay]
    apply introduce (by omega)
    intro x _ _
    apply ih (by simp only [Series.drop]; omega)
    rw [Series.twice,Nat.add_comm 1]
    exact d

theorem supply {a : Series} (h : a.Long k) (z : a.hit 0) :
    Deriv (p+2) [] (first k) (form k p a) := by
  have g := h.1
  apply introduce (by omega)
  intro x _ e
  apply delayed (by simp only [Series.drop]; omega)
  rw [Series.twice,Nat.add_comm 1, e z]
  rfl

end FrontierResearch.TailDemand
