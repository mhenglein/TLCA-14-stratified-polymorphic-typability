import FrontierResearch.Beta

namespace FrontierResearch
open Term

/-- At the root d = 0 means no free term variables. -/
def Scoped (d : Nat) : Term → Prop
  | .var i => i < d
  | .lam t => Scoped (d+1) t
  | .app t u => Scoped d t ∧ Scoped d u

theorem Scoped.ren (b : Scoped d t) (f : ∀ i, i < d → ρ i < k) :
    Scoped k (t.ren ρ) := by
  induction t generalizing d k ρ with
  | var => exact f _ b
  | app _ _ l r => exact ⟨l b.1 f,r b.2 f⟩
  | lam t h =>
    apply h (d := d+1) (k := k+1) (ρ := liftIndex ρ) b
    intro i e
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (f i (Nat.lt_of_succ_lt_succ e))

theorem Scoped.keepRen (b : Scoped d t) (f : ∀ i, i < d → ρ i = i) :
    t.ren ρ = t := by
  induction t generalizing d ρ with
  | var i => rw [Term.ren,f _ b]
  | app _ _ l r => rw [Term.ren,l b.1 f,r b.2 f]
  | lam t h =>
    rw [Term.ren,h (d := d+1) b]
    intro i e
    cases i with
    | zero => rfl
    | succ i => rw [liftIndex,f i (by omega)]

theorem Scoped.keepSub (b : Scoped d t) (f : ∀ i, i < d → σ i = Term.var i) :
    t.subst σ = t := by
  induction t generalizing d σ with
  | var i => exact f _ b
  | app _ _ l r => rw [subst,l b.1 f,r b.2 f]
  | lam t h =>
    rw [subst,h (d := d+1) b]
    intro i e
    cases i with
    | zero => rfl
    | succ i => rw [liftTerms,f i (by omega)]; rfl

theorem Scoped.sub (b : Scoped d t) (f : ∀ i, i < d → Scoped k (σ i)) :
    Scoped k (t.subst σ) := by
  induction t generalizing d k σ with
  | var i => exact f i b
  | app _ _ l r => exact ⟨l b.1 f,r b.2 f⟩
  | lam t h =>
    apply h (d := d+1) (k := k+1) (σ := liftTerms σ) b
    intro i e
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i =>
      exact (f i (Nat.lt_of_succ_lt_succ e)).ren (fun _ h => Nat.succ_lt_succ h)

theorem Scoped.step (b : Scoped d t) (s : Beta t p u) : Scoped d u := by
  induction s generalizing d with
  | root =>
    have a : Scoped (d+1) _ := b.1
    apply a.sub
    intro i e
    cases i with
    | zero => exact b.2
    | succ i => exact Nat.lt_of_succ_lt_succ e
  | body _ h => exact h (d := d+1) b
  | fn _ h => exact ⟨h b.1,b.2⟩
  | arg _ h => exact ⟨b.1,h b.2⟩

end FrontierResearch
