import FrontierResearch.Transport
namespace FrontierResearch
namespace Term

def liftTerms (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i+1 => (σ i).shift

def subst (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .lam t => .lam (t.subst (liftTerms σ))
  | .app s t => .app (s.subst σ) (t.subst σ)

def single (u : Term) : Nat → Term
  | 0 => u
  | i+1 => .var i

theorem undoRen (t : Term) {σ : Nat → Term} {ρ : Nat → Nat}
    (e : ∀ i, σ (ρ i) = .var i) : (t.ren ρ).subst σ = t := by
  induction t generalizing σ ρ with
  | var => exact e _
  | app _ _ l r => rw [ren,subst,l e,r e]
  | lam _ p =>
    rw [ren,subst,p]
    intro i
    cases i with
    | zero => rfl
    | succ i => rw [liftIndex,liftTerms,e]; rfl

theorem eraseArgument (t u : Term) : t.shift.subst (single u) = t :=
  undoRen t (fun _ => rfl)

/-- Capture control. The free argument moves past an inner binder. -/
theorem captureControl :
    (lam (.app (.var 1) (.var 0))).subst (single (.var 0)) =
      lam (.app (.var 1) (.var 0)) := rfl

end Term

inductive Side where
  | body | fn | arg
  deriving DecidableEq

/-- Every strong beta step, including steps in discarded subterms.
The empty address denotes contraction at the root. -/
inductive Beta : Term → List Side → Term → Prop where
  | root : Beta (.app (.lam b) u) [] (b.subst (Term.single u))
  | body : Beta t p v → Beta (.lam t) (.body :: p) (.lam v)
  | fn : Beta t p v → Beta (.app t u) (.fn :: p) (.app v u)
  | arg : Beta t p v → Beta (.app u t) (.arg :: p) (.app u v)

def Final (t : Term) := ∀ ⦃p v⦄, Beta t p v → False

def OnlyRoot (t u : Term) :=
  Beta t [] u ∧ ∀ ⦃p v⦄, Beta t p v → p = [] ∧ v = u

/-- All paths are prefixes of two contractions at the root, ending in z. -/
def TwoRoots (t z : Term) :=
  ∃ u, OnlyRoot t u ∧ OnlyRoot u z ∧ Final z

theorem Final.var : Final (.var i) := by intro p v h; cases h

theorem Final.lam (h : Final t) : Final (.lam t) := by
  intro p v b
  cases b with
  | body s => exact h s

theorem Final.dup : Final dup := by
  apply Final.lam
  intro p v b
  cases b with
  | fn s | arg s => exact Final.var s

theorem onlyBeta (l : Final b) (r : Final u) :
    OnlyRoot (.app (.lam b) u) (b.subst (Term.single u)) := by
  refine ⟨.root,?_⟩
  intro p v h
  cases h with
  | root => exact ⟨rfl,rfl⟩
  | fn s => exact (l.lam s).elim
  | arg s => exact (r s).elim

theorem duplicateRoot (h : Final u) : OnlyRoot (.app dup u) (.app u u) := by
  have b : Final (.app (.var 0) (.var 0)) := by
    intro p v e
    exact Final.dup (.body e)
  exact onlyBeta b h

end FrontierResearch
