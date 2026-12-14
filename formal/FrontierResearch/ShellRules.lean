import FrontierResearch.OpaqueControls
import FrontierResearch.HeadBalance

namespace FrontierResearch.Shell
open Term

/-- Ordinary schemes with any left side, including a variable or abstraction.
Every simultaneous substitution for free variables is allowed. -/
inductive Hit (r : Term × Term → Prop) : Term → Term → Prop where
  | use : r (a,b) → (σ : Nat → Term) → Hit r (a.subst σ) (b.subst σ)
  | under : Hit r a b → Hit r (.lam a) (.lam b)
  | fn : Hit r a b → Hit r (.app a c) (.app b c)
  | arg : Hit r a b → Hit r (.app c a) (.app c b)

/-- Add strong beta and, if enabled, selective copying. -/
def Step (copy : Bool) (r : Term × Term → Prop) (t u : Term) :=
  Opaque.Step copy (fun _ => False) t u ∨ Hit r t u

def Stops (copy : Bool) (r : Term × Term → Prop) (t : Term) :=
  Acc (fun u v => Step copy r v u) t

structure Admits (n : Nat) (copy : Bool) (r : Term × Term → Prop) : Prop where
  stops : ∀ {t}, Typable n t → Stops copy r t
  forward : ∀ {t u}, Typable n t → Step copy r t u → Typable n u

theorem Hit.map (s : Hit r t u) (σ : Nat → Term) :
    Hit r (t.subst σ) (u.subst σ) := by
  induction s generalizing σ with
  | use h τ =>
    let ρ := fun i => (τ i).subst σ
    have e (v : Term) : (v.subst τ).subst σ = v.subst ρ :=
      Opaque.compose _ (fun _ => rfl)
    rw [e,e]
    exact .use h _
  | under _ ih => exact .under (ih _)
  | fn _ ih => exact .fn (ih _)
  | arg _ ih => exact .arg (ih _)

theorem Step.map (s : Step c r t u) (σ : Nat → Term) :
    Step c r (t.subst σ) (u.subst σ) :=
  s.imp (fun h => h.map _) (fun h => h.map _)

theorem asSub (t : Term) (ρ : Nat → Nat) :
    t.ren ρ = t.subst (fun i => .var (ρ i)) := by
  induction t generalizing ρ with
  | var => rfl
  | app _ _ l h => rw [ren,subst,l,h]
  | lam _ ih =>
    rw [ren,subst,ih]
    have e : liftTerms (fun i => .var (ρ i)) = fun i => .var (liftIndex ρ i) := by
      funext i; cases i <;> rfl
    rw [e]

theorem Step.shifted (s : Step c r t u) : Step c r t.shift u.shift := by
  simp only [shift,asSub]
  exact s.map _

theorem Step.lam (s : Step c r t u) : Step c r (.lam t) (.lam u) :=
  s.imp .under .under

theorem Step.left (s : Step c r t u) : Step c r (.app t a) (.app u a) :=
  s.imp .fn .fn

theorem Step.right (s : Step c r t u) : Step c r (.app a t) (.app a u) :=
  s.imp .arg .arg

theorem Step.beta (s : Beta t p u) : Step c r t u := by
  induction s with
  | root => exact .inl .beta
  | body _ h => exact h.lam
  | fn _ h => exact h.left
  | arg _ h => exact h.right

inductive Path (c : Bool) (r : Term × Term → Prop) : Term → Term → Prop where
  | here : Path c r t t
  | next : Step c r t u → Path c r u v → Path c r t v

def Quiet (c : Bool) (r : Term × Term → Prop) (t : Term) := ∀ u, ¬ Step c r t u

theorem finish (s : Stops c r t) : ∃ v, Path c r t v ∧ Quiet c r v := by
  induction s with
  | intro t _ ih =>
    by_cases h : ∃ u, Step c r t u
    · obtain ⟨u,p⟩ := h
      obtain ⟨v,l,a⟩ := ih u p
      exact ⟨v,.next p l,a⟩
    · exact ⟨t,.here,fun u p => h ⟨u,p⟩⟩

theorem Quiet.final (q : Quiet c r v) : Final v := fun _ _ s => q _ (.beta s)

end FrontierResearch.Shell
