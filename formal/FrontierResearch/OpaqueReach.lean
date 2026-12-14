import FrontierResearch.OpaqueWitness

namespace FrontierResearch.Opaque
open Term

/-- Largest index plus one at a reference to slot i. Zero if there is none. -/
def reach (i : Nat) : Term → Nat
  | .var j => if i = j then i+1 else 0
  | .app f a => max (reach i f) (reach i a)
  | .lam b => reach (i+1) b

theorem miss (t : Term) (h : ∀ j, ρ j = i → reach j t = 0) : reach i (t.ren ρ) = 0 := by
  induction t generalizing i ρ with
  | var j =>
    have ne : i ≠ ρ j := by
      intro e
      simpa [reach] using h j e.symm
    simp [ren,reach,ne]
  | app f a l r =>
    simp only [reach,Nat.max_eq_zero_iff] at h
    rw [ren,reach,l (fun j e => (h j e).1),r (fun j e => (h j e).2)]
    rfl
  | lam t ih =>
    rw [ren,reach]
    apply ih
    intro j e
    cases j with
    | zero => cases e
    | succ j => exact h j (Nat.succ.inj e)

/-- A substitution that leaves slot i untouched, with all other images
avoiding i, preserves every reference to that slot. -/
def Protect (i : Nat) (σ : Nat → Term) :=
  σ i = .var i ∧ ∀ j, j ≠ i → reach i (σ j) = 0

theorem protectNew (σ : Nat → Term) : Protect 0 (liftTerms σ) := by
  refine ⟨rfl,?_⟩
  intro j e
  cases j with
  | zero => exact (e rfl).elim
  | succ j => exact miss (ρ := Nat.succ) (σ j) (by intro m z; cases z)

theorem Protect.lift (h : Protect i σ) : Protect (i+1) (liftTerms σ) := by
  refine ⟨by rw [liftTerms,h.1]; rfl,?_⟩
  intro j e
  cases j with
  | zero => simp [liftTerms,reach]
  | succ j =>
    apply miss (ρ := Nat.succ) (σ j)
    intro m q
    cases Nat.succ.inj q
    exact h.2 j (fun a => e (congrArg Nat.succ a))

theorem keep (t : Term) (h : Protect i σ) : reach i (t.subst σ) = reach i t := by
  induction t generalizing i σ with
  | var j =>
    by_cases e : j = i
    · subst j; rw [subst,h.1]
    · rw [subst,h.2 _ e,reach,if_neg (Ne.symm e)]
  | app f a l r => rw [subst,reach,reach,l h,r h]
  | lam t ih => rw [subst,reach,reach,ih h.lift]

theorem twoLinks (i k : Nat) : reach i (twice i k) = i+k+1 := by
  induction k generalizing i with
  | zero => simp [twice,reach]
  | succ k ih => rw [twice,reach,ih]; omega

theorem oneLink (i k : Nat) : reach i (delay i k) = i+k+1 := by
  induction k generalizing i with
  | zero => simp [delay,reach]
  | succ k ih => rw [delay,reach,ih]; omega

/-- How far the first lambda of a term reaches into its body. -/
def extent : Term → Nat
  | .lam b => reach 0 b
  | _ => 0

theorem lambdaHole (e : t.subst σ = .lam b) (lt : extent t < reach 0 b) :
    ∃ i, t = .var i := by
  cases t with
  | var j => exact ⟨j,rfl⟩
  | app => cases e
  | lam t =>
    rw [subst] at e
    cases e
    rw [keep t (protectNew σ)] at lt
    exact (Nat.lt_irrefl _ lt).elim

end FrontierResearch.Opaque
