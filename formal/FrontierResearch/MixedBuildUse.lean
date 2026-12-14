import FrontierResearch.MixedBuildPrefix

namespace FrontierResearch.MixedBuild
open Ty SpineBound MixedLower

/-- Only the first q inputs may still need to be fixed. -/
theorem specialize {a b : Row} (v : Deriv (p+2) Γ t (form p a)) (e : a.height = b.height)
    (u : ∀ d x, a.slot d = some x → b.slot d = some x)
    (m : q ≤ p+1) (g : ∀ d, q ≤ d → a.slot d = b.slot d) :
    Deriv (p+2) Γ t (form p b) := by
  induction q generalizing a with
  | zero =>
    rw [← Row.eqOf e (fun d => g d (Nat.zero_le _))]
    exact v
  | succ q ih =>
    by_cases h : a.slot q = b.slot q
    · apply ih v e u (by omega)
      intro d hd
      exact if k : q=d then k ▸ h else g d (by omega)
    have z : a.slot q = none := by
      cases f : a.slot q with
      | none => rfl
      | some x => exact (h (f.trans (u q x f).symm)).elim
    obtain ⟨x,w⟩ : ∃ x, b.slot q = some x := by
      cases f : b.slot q with
      | none => exact (h (z.trans f.symm)).elim
      | some x => exact ⟨x,rfl⟩
    apply ih (a := a.set q x) _ e _ (by omega)
    · intro d hd
      by_cases k : q = d
      · subst d
        simpa [Row.set] using w.symm
      · simpa [Row.set,k] using g d (by omega)
    · rw [form,setRaw _ _ z (by omega)]
      exact TailDemand.fixAt v (flexible _ _) x.property (by omega)
    · intro d y hy
      by_cases k : q = d
      · subst d
        simp [Row.set] at hy
        exact hy ▸ w
      · exact u _ _ (by simpa [Row.set,k] using hy)

theorem eliminate {a : Row} (m : 0 < a.height) (cx : Closed x)
    (v : Deriv (p+2) Γ f (form p a))
    (d : Deriv (p+2) Γ t (pick (a.slot 0) x)) :
    Deriv (p+2) Γ (.app f t) (form p (a.drop 1)) := by
  have w := TailDemand.pop v (flexible p a) cx
  have h := (flexible p a).rest cx
  rw [expose p m] at w h
  have z := TailDemand.consume (pickClosed _ cx) h w d
  rw [TailDemand.bindNext] at z
  exact z

theorem introduce {a : Row} (m : 0 < a.height)
    (v : ∀ y, Deriv (p+2) (pick (a.slot 0) (.atom y)::Γ) t (form p (a.drop 1))) :
    Deriv (p+2) Γ (.lam t) (form p a) := by
  apply TailDemand.push
  intro y
  have h := (flexible p a).rest (u := .atom y) True.intro
  rw [expose p m] at h ⊢
  apply TailDemand.abstractInput (pickClosed _ (x := .atom y) True.intro) h
  rw [TailDemand.bindNext]
  exact v y

end FrontierResearch.MixedBuild
