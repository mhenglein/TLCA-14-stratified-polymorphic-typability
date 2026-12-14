import FrontierResearch.TailBuildMove

namespace FrontierResearch.TailDemand
open Ty SpineBound

open scoped Classical in
noncomputable def chosen (k p : Nat) (a : Series) (x : Ty) : Ty :=
  if a.hit 0 then form k p (a.drop (k+1)) else x

theorem chooseClosed (k p) (a : Series) (c : Closed x) : Closed (chosen k p a x) := by
  unfold chosen
  split
  · exact valid _ _ _
  · exact c

theorem expose (k p) {a : Series} (m : 0 < a.height) (x : Ty) :
    openAt x p (raw k p a) = .arr (chosen k p a x) (.all (raw k p (a.drop 1))) := by
  rw [raw,if_neg (by omega),openAt,openAt,(Ty.unchanged (scope k p _)).1,chosen]
  split
  · exact congrArg (fun t => Ty.arr t _) (Ty.unchanged
      (Ty.weaken (valid k p _) (Nat.zero_le p))).1
  · simp only [openAt,if_true]

theorem eliminate {a : Series} (m : 0 < a.height) (cx : Closed x)
    (v : Deriv (p+2) Γ f (form k p a))
    (d : Deriv (p+2) Γ t (chosen k p a x)) :
    Deriv (p+2) Γ (.app f t) (form k p (a.drop 1)) := by
  have w := pop v (flexible k p a) cx
  have h := (flexible k p a).rest cx
  rw [expose k p m] at w h
  have z := consume (chooseClosed _ _ _ cx) h w d
  rw [bindNext] at z
  exact z

theorem introduce {a : Series} (m : 0 < a.height)
    (v : ∀ x, Closed x → (a.hit 0 → x = form k p (a.drop (k+1))) →
      Deriv (p+2) (x::Γ) t (form k p (a.drop 1))) :
    Deriv (p+2) Γ (.lam t) (form k p a) := by
  apply push
  intro y
  have h := (flexible k p a).rest (u := .atom y) True.intro
  rw [expose k p m] at h ⊢
  have c := chooseClosed k p a (x := .atom y) True.intro
  apply abstractInput c h
  rw [bindNext]
  exact v _ c fun e => by rw [chosen,if_pos e]

end FrontierResearch.TailDemand
