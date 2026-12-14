import FrontierResearch.TailBuildUse

namespace FrontierResearch.TailDemand
open Ty SpineBound

theorem Budget.right (r : Budget n q (.arr a b)) : Budget n q b := by
  intro i l
  have w := r i l
  rw [level] at w
  unfold forkCost at w
  split at w <;> omega

/-- Opening the remaining prefix does not change the closed domain. -/
theorem consume (c : Closed a) (r : Budget n q (.arr a b))
    (v : Deriv n Γ f (bindAll q (.arr a b))) (d : Deriv n Γ t a) :
    Deriv n Γ (.app f t) (bindAll q b) := by
  induction q generalizing b with
  | zero => exact .app v d
  | succ q ih =>
    apply push
    intro x
    have w := pop v r (u := .atom x) True.intro
    have h := r.rest (u := .atom x) True.intro
    rw [openAt,(Ty.unchanged (Ty.weaken c (Nat.zero_le q))).1] at w h
    exact ih h w

theorem abstractInput (c : Closed a) (r : Budget n q (.arr a b))
    (v : Deriv n (a::Γ) t (bindAll q b)) :
    Deriv n Γ (.lam t) (bindAll q (.arr a b)) := by
  induction q generalizing b with
  | zero => exact .lam c v
  | succ q ih =>
    apply push
    intro x
    have h := r.rest (u := .atom x) True.intro
    rw [openAt,(Ty.unchanged (Ty.weaken c (Nat.zero_le q))).1] at h ⊢
    exact ih h (pop v r.right True.intro)

end FrontierResearch.TailDemand
