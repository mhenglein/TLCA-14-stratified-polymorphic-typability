import FrontierResearch.ShellSupply
import FrontierResearch.Drop

namespace FrontierResearch.SmallCalls
open Term Ty Shell Relay Only

/-- Left-associated application. The inputs keep their original positions. -/
def feed : (j : Nat) → Term → (Fin j → Term) → Term
  | 0, t, _ => t
  | j+1, t, u => .app (feed j t (fun i => u i.castSucc)) (u (Fin.last j))

/-- Remove the distinguished binder i. Every use must take a first
argument and at least k-1 more. Retain all the ignored arguments. -/
inductive Inline (k : Nat) : Nat → (Nat → Nat) → Term → Term → Prop where
  | var : h ≠ i → Inline k i ρ (.var h) (.var (ρ h))
  | lam : Inline k (i+1) (liftIndex ρ) t v → Inline k i ρ (.lam t) (.lam v)
  | app : Inline k i ρ t v → Inline k i ρ u w → Inline k i ρ (.app t u) (.app v w)
  | hit {j : Nat} {a b : Fin j → Term} : j ≤ k → k ≤ j+1 →
      Inline k i ρ t u → (∀ l, Inline k i ρ (a l) (b l)) →
      Inline k i ρ (feed j (.app (.var i) t) a) (feed j (hold k u) b)

theorem feedRun {a b : Fin j → Term} (p : Run (t.subst σ) u)
    (q : ∀ l, Run ((a l).subst σ) (b l)) :
    Run ((feed j t a).subst σ) (feed j u b) := by
  induction j with
  | zero => exact p
  | succ j ih =>
    rw [feed,feed,subst]
    exact (ih (a := fun i => a i.castSucc) (b := fun i => b i.castSucc)
      (fun i => q _)).fn.trans (q _).arg

theorem head (k : Nat) (t : Term) : Run (.app (first k) t) (hold k t) := by
  have s := Beta.root (b := delay 0 k) (u := t)
  rw [held] at s
  exact .one s

theorem Inline.steps (p : Inline k i ρ t u) (e : σ i = first k)
    (r : ∀ h, h ≠ i → σ h = .var (ρ h)) : Run (t.subst σ) u := by
  induction p generalizing σ with
  | var ne => rw [subst,r _ ne]; exact .refl _
  | lam _ ih =>
    refine (ih (σ := liftTerms σ) ?_ ?_).lam
    · rw [liftTerms,e,shift,firstRen]
    · intro j ne
      cases j with
      | zero => rfl
      | succ j => rw [liftTerms,r j (fun z => ne (congrArg Nat.succ z))]; rfl
  | app _ _ f a => exact (f e r).fn.trans (a e r).arg
  | hit _ _ _ _ h a =>
    apply feedRun _ (fun j => a j e r)
    rw [subst,subst,e]
    exact (h e r).arg.trans (head k _)

theorem forward (p : Inline k 0 Nat.pred t u) :
    Run (.app (.lam t) (first k)) u := by
  apply (Run.one Beta.root).trans
  apply p.steps rfl
  intro j ne
  cases j with
  | zero => exact (ne rfl).elim
  | succ => rfl

end FrontierResearch.SmallCalls
