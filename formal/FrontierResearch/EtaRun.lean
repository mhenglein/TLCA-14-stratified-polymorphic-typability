import FrontierResearch.Eta

namespace FrontierResearch
open Term

theorem renComp (t : Term) (ρ τ : Nat → Nat) :
    (t.ren ρ).ren τ = t.ren (τ ∘ ρ) := by
  induction t generalizing ρ τ with
  | var => rfl
  | app _ _ l r => rw [ren,ren,ren,l,r]
  | lam _ p =>
    have e : liftIndex (τ ∘ ρ) = liftIndex τ ∘ liftIndex ρ := by
      funext i; cases i <;> rfl
    rw [ren,ren,ren,p,e]

theorem renSub (t : Term) (p : ∀ i, σ (ρ i) = (τ i : Term).ren π) :
    (t.ren ρ).subst σ = (t.subst τ).ren π := by
  induction t generalizing σ ρ τ π with
  | var => exact p _
  | app _ _ l r => rw [ren,subst,subst,ren,l p,r p]
  | lam _ q =>
    rw [ren,subst,subst,ren,q]
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      rw [liftIndex,liftTerms,liftTerms,p,shift,renComp,renComp]
      rfl

theorem substExpand (k : Nat) (t : Term) (σ : Nat → Term) :
    (expand k t).subst σ = expand k (t.subst σ) := by
  induction k generalizing t σ with
  | zero => rfl
  | succ k h =>
    rw [expand,subst,h,expand,subst,shift,renSub _ (τ := σ) (π := Nat.succ) (fun _ => rfl)]
    rfl

theorem expandFinal (k : Nat) (h : Final t) (z : arity t = 0) : Final (expand k t) := by
  induction k generalizing t with
  | zero => exact h
  | succ k p =>
    exact (p ((h.renamed Nat.succ).app .var ((arityRen _ _).trans z)) rfl).lam

theorem etaFinal (k : Nat) : Final (eta k) := (expandFinal _ .var rfl).lam

theorem expandArity (k : Nat) (t : Term) (z : arity t = 0) : arity (expand k t) = k := by
  induction k generalizing t with
  | zero => exact z
  | succ k p => rw [expand,arity,p _ rfl]

/-- A unique beta redex, including its address and contractum. -/
def UniqueStep (t u : Term) :=
  ∃ p, Beta t p u ∧ ∀ ⦃q v⦄, Beta t q v → q = p ∧ v = u

theorem OnlyRoot.unique (h : OnlyRoot t u) : UniqueStep t u := ⟨[],h⟩

theorem UniqueStep.body (h : UniqueStep t u) : UniqueStep (.lam t) (.lam u) := by
  obtain ⟨p,b,s⟩ := h
  refine ⟨_,.body b,?_⟩
  intro q v m
  cases m with
  | body e =>
    obtain ⟨rfl,rfl⟩ := s e
    exact ⟨rfl,rfl⟩

theorem UniqueStep.fn (h : UniqueStep t u) (z : arity t = 0) :
    UniqueStep (.app t (.var i)) (.app u (.var i)) := by
  obtain ⟨p,b,s⟩ := h
  refine ⟨_,.fn b,?_⟩
  intro q v m
  cases m with
  | root => simp [arity] at z
  | arg e => exact (Final.var e).elim
  | fn e =>
    obtain ⟨rfl,rfl⟩ := s e
    exact ⟨rfl,rfl⟩

theorem expandStep (k : Nat) (z : arity t = 0)
    (h : ∀ ρ, UniqueStep (t.ren ρ) (u.ren ρ)) : UniqueStep (expand k t) (expand k u) := by
  induction k generalizing t u with
  | zero => simpa only [renId,expand] using h id
  | succ k p =>
    rw [expand,expand]
    apply UniqueStep.body
    apply p rfl
    intro ρ
    rw [ren,ren,ren,shift,renComp,renComp]
    exact (h _).fn ((arityRen _ _).trans z)

theorem exposeStep (k : Nat) (h : Final t) :
    UniqueStep (expand (k+1) (.lam t)) (.lam (expand k t)) := by
  apply UniqueStep.body
  apply expandStep _ rfl
  intro ρ
  rw [ren,shift,ren,ren,ren,renComp]
  apply OnlyRoot.unique
  have q := onlyBeta (h.renamed (liftIndex ρ ∘ liftIndex Nat.succ)) (Final.var (i := ρ 0))
  have idSub : ∀ u : Term, u.subst Term.var = u := by
    intro u
    simpa only [renId] using undoRen u (ρ := id) (σ := Term.var) (fun _ => rfl)
  rw [renSub _ (τ := Term.var) (π := ρ) (by intro i; cases i <;> rfl),idSub] at q
  exact q

/-- Every maximal strong reduction has exactly this length and result. -/
inductive Chain : Nat → Term → Term → Prop where
  | stop : Final t → Chain 0 t t
  | next : UniqueStep t u → Chain k u v → Chain (k+1) t v

theorem Chain.body (h : Chain k t u) : Chain k (.lam t) (.lam u) := by
  induction h with
  | stop e => exact .stop e.lam
  | next p _ l => exact .next p.body l

theorem contractExpand (h : Final t) (p : k ≤ arity t) : Chain k (expand k t) t := by
  induction k generalizing t with
  | zero => exact .stop h
  | succ k l =>
    cases t with
    | var | app => simp [arity] at p
    | lam t =>
      have f : Final t := fun _ _ s => h (.body s)
      exact .next (exposeStep _ f) (l f (Nat.le_of_succ_le_succ p)).body

theorem etaRunAll (k : Nat) : Chain (k+2) (.app dup (eta k)) (eta k) := by
  have a : arity (eta k) = k+1 := by rw [eta,arity,expandArity _ _ rfl]
  have f := etaFinal k
  have q := onlyBeta (expandFinal k (Final.var (i := 0)) rfl) f
  rw [substExpand,subst,single] at q
  exact .next (duplicateRoot f).unique (.next q.unique (contractExpand f (by omega)))

end FrontierResearch
