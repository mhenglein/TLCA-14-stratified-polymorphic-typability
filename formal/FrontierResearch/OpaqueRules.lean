import FrontierResearch.OpaqueProgress

namespace FrontierResearch.Opaque
open Term

/-- Ordinary application patterns. Only free variables are holes.
There is no restriction on the right-hand term. -/
structure Rule where
  fn : Term
  arg : Term
  out : Term

def Rule.width (p : Rule) := max (extent p.fn) (extent p.arg)

/-- Strong reduction. Rules may rewrite neutral terms and normal forms.
β and selective substitution act even beyond the pattern bound. -/
inductive Step (copy : Bool) (rules : Rule → Prop) : Term → Term → Prop where
  | beta : Step copy rules (.app (.lam b) a) (b.subst (single a))
  | select : copy = true → SomeUses 0 a.shift b d → Step copy rules (.app (.lam b) a) (.app (.lam d) a)
  | applyRule : rules ⟨f,a,u⟩ → (σ : Nat → Term) →
      Step copy rules (.app (f.subst σ) (a.subst σ)) (u.subst σ)
  | under : Step copy rules b d → Step copy rules (.lam b) (.lam d)
  | fn : Step copy rules f g → Step copy rules (.app f a) (.app g a)
  | arg : Step copy rules a c → Step copy rules (.app f a) (.app f c)

/-- Every substitution instance of a step is again a step. -/
theorem compose (t : Term) (h : ∀ i, (σ i : Term).subst τ = ρ i) :
    (t.subst σ).subst τ = t.subst ρ := by
  induction t generalizing σ τ ρ with
  | var => exact h _
  | app _ _ l r => rw [subst,subst,subst,l h,r h]
  | lam _ ih =>
    rw [subst,subst,subst]
    apply congrArg lam
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => rw [liftTerms,liftTerms,Square.throughSub,h]

theorem SomeUses.map (p : SomeUses i a b d) (e : σ i = .var i) :
    SomeUses i (a.subst σ) (b.subst σ) (d.subst σ) := by
  induction p generalizing σ with
  | hit => rw [subst,e]; exact .hit
  | fn _ ih => exact .fn (ih e)
  | arg _ ih => exact .arg (ih e)
  | both _ _ l r => exact .both (l e) (r e)
  | @under i a _ _ _ ih =>
    have h := ih (σ := liftTerms σ) (by rw [liftTerms,e]; rfl)
    rw [Square.throughSub] at h
    exact .under h

theorem Step.map (p : Step copy rules t u) (σ : Nat → Term) :
    Step copy rules (t.subst σ) (u.subst σ) := by
  induction p generalizing σ with
  | @beta b a =>
    have e : (b.subst (liftTerms σ)).subst (single (a.subst σ)) =
        (b.subst (single a)).subst σ := by
      let ρ := fun i => (single a i).subst σ
      rw [compose b (ρ := ρ),compose b (ρ := ρ) (σ := single a) (fun _ => rfl)]
      intro i
      cases i with
      | zero => rfl
      | succ j => exact eraseArgument _ _
    rw [← e]
    exact .beta
  | select enabled h =>
    have p := h.map (σ := liftTerms σ) rfl
    rw [Square.throughSub] at p
    exact .select enabled p
  | @applyRule f a u h τ =>
    let ρ := fun i => (τ i).subst σ
    have e (t : Term) : (t.subst τ).subst σ = t.subst ρ := compose t (fun _ => rfl)
    rw [subst,e,e,e]
    exact .applyRule h _
  | under _ ih => exact .under (ih _)
  | fn _ ih => exact .fn (ih _)
  | arg _ ih => exact .arg (ih _)

theorem noVariable (p : Step copy rules (.var i) t) : False := by cases p

theorem noProjection (p : Step copy rules (first k) t) : False := by
  suffices ∀ i t, Step copy rules (delay i k) t → False by
    cases p with
    | under s => exact this _ _ s
  clear p
  induction k with
  | zero => exact fun _ _ s => noVariable s
  | succ k ih =>
    intro i t s
    rw [delay] at s
    cases s with
    | under f => exact ih _ _ f

theorem insideCover (p : Cover k t) (s : Step copy rules t u) : Cover k u := by
  induction k generalizing t u with
  | zero => trivial
  | succ k ih =>
    cases t with
    | var | app => cases p
    | lam t =>
      cases s with
      | under r => exact ih (t := t) p r

end FrontierResearch.Opaque
