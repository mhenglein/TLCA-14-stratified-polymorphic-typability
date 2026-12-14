import FrontierResearch.ShellQuiet

namespace FrontierResearch.Shell
open Term Opaque

variable {t : Term}

def inside (j : Nat) := Term.app (.var 0) (delay 0 j)
def receiver (j : Nat) := Term.lam (inside j)
def challenge (j k : Nat) := Term.app (receiver j) (first k)

theorem delayArity (i s : Nat) : arity (delay i s) = s := by
  induction s generalizing i with
  | zero => rfl
  | succ _ ih => rw [delay,arity,ih]

/-- A reference to a protected binder cannot be introduced by a slot. -/
theorem protectedVar (e : t.subst σ = .var i) (h : Protect i σ) : t = .var i := by
  cases t with
  | var l =>
    by_cases eq : l = i
    · rw [eq]
    · have p := h.2 l eq
      change σ l = .var i at e
      simp [e,reach] at p
  | app | lam => cases e

theorem protectedDelay (e : t.subst σ = delay i s) (h : Protect i σ) :
    t = delay i s := by
  induction s generalizing t i σ with
  | zero => exact protectedVar e h
  | succ s ih =>
    cases t with
    | var l =>
      have a := keep (.var l) h
      rw [e,oneLink,reach] at a
      split at a <;> omega
    | app => cases e
    | lam q =>
      rw [subst,delay] at e
      exact congrArg lam (ih (lam.inj e) h.lift)

theorem matchFirst (e : t.subst σ = first k) :
    (∃ i, t = .var i) ∨ t = first k := by
  cases t with
  | var i => exact .inl ⟨i,rfl⟩
  | app => cases e
  | lam => exact .inr (congrArg lam (protectedDelay (lam.inj e) (protectNew σ)))

theorem matchReceiver (e : t.subst σ = receiver j) :
    (∃ i, t = .var i) ∨ t = receiver j := by
  cases t with
  | var i => exact .inl ⟨i,rfl⟩
  | app => cases e
  | lam q =>
    have b : q.subst (liftTerms σ) = inside j := lam.inj e
    cases q with
    | var l =>
      have a := keep (.var l) (protectNew σ)
      rw [b,inside,reach,reach,oneLink,reach] at a
      cases l with
      | zero => cases b
      | succ => simp at a
    | lam => cases b
    | app f a =>
      obtain ⟨u,v⟩ := app.inj b
      exact .inr (congrArg lam (congr (congrArg app (protectedVar u (protectNew σ)))
        (protectedDelay v (protectNew σ))))

/-- A pattern for a string ending at an outer slot is itself a string
ending at an outer slot. It may stop earlier. -/
theorem matchDelay (e : t.subst σ = delay i s) : ∃ j k, t = delay j k := by
  induction s generalizing t i σ with
  | zero =>
    cases t with
    | var j => exact ⟨j,0,rfl⟩
    | app | lam => cases e
  | succ s ih =>
    cases t with
    | var j => exact ⟨j,0,rfl⟩
    | app => cases e
    | lam b =>
      have a : b.subst (liftTerms σ) = delay (i+1) s := lam.inj e
      obtain ⟨j,k,rfl⟩ := ih a
      cases j with
      | zero =>
        have v := keep (delay 0 k) (protectNew σ)
        rw [a,oneLink] at v
        have q := miss (i := 0) (ρ := Nat.succ) (delay i s) (by intro j h; cases h)
        rw [Switch.delayMap i (i+1) s Nat.succ rfl] at q
        omega
      | succ j => exact ⟨j,k+1,rfl⟩

end FrontierResearch.Shell
