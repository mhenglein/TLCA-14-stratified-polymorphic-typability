import FrontierResearch.Beta
import FrontierResearch.Composition

namespace FrontierResearch
open Term

/-- Wrap t under k abstractions. Only used on terms invariant under renaming. -/
def wrap : Nat → Term → Term
  | 0, t => t
  | k+1, t => .lam (wrap k t)

def outcome (k : Nat) := wrap k (first k)

theorem delayRen (i k : Nat) (ρ : Nat → Nat) (fixed : ρ i = i) :
    (delay i k).ren ρ = delay i k := by
  induction k generalizing i ρ with
  | zero => simp [delay,ren,fixed]
  | succ k h => rw [delay,ren,h _ _ (by simp [liftIndex,fixed])]

theorem firstRen (k : Nat) (ρ : Nat → Nat) : (first k).ren ρ = first k := by
  unfold first
  rw [ren,delayRen _ _ _ rfl]

theorem wrapRen (t : Term) (h : ∀ ρ, t.ren ρ = t) (k : Nat) (ρ : Nat → Nat) :
    (wrap k t).ren ρ = wrap k t := by
  induction k generalizing ρ with
  | zero => exact h ρ
  | succ k p => rw [wrap,ren,p]

theorem substDelay (i k : Nat) (σ : Nat → Term) (e : σ i = first j) :
    (delay i k).subst σ = wrap k (first j) := by
  induction k generalizing i σ with
  | zero => exact e
  | succ k p =>
    rw [delay,subst,wrap,p (i+1) (liftTerms σ)]
    rw [liftTerms,e,shift,firstRen]

theorem delayFinal (i k : Nat) : Final (delay i k) := by
  induction k generalizing i with
  | zero => exact .var
  | succ k h => exact (h (i+1)).lam

theorem wrapFinal (h : Final t) (k : Nat) : Final (wrap k t) := by
  induction k with
  | zero => exact h
  | succ _ p => exact p.lam

theorem wrapTypable (h : Typable n t) (e : ∀ ρ, t.ren ρ = t) (k : Nat) :
    Typable n (wrap k t) := by
  induction k with
  | zero => exact h
  | succ k p =>
    obtain ⟨Γ,a,c,d⟩ := p
    have l := d.discard c
    unfold Term.discard shift at l
    rw [wrapRen _ e] at l
    exact ⟨_,_,c,l⟩

theorem outcomeAny (k n : Nat) : Typable n (outcome k) :=
  wrapTypable ⟨[],_,by simp [Clean],projectionType k n⟩ (firstRen k) k

/-- The (r+2)-nd selector on r+k+2 arguments always discards
the first argument. The number of inputs *after* the selected one
matters only for the first selector. -/
theorem laterSelector (r k n : Nat) :
    Typable n (.app dup (wrap (r+1) (first k))) ↔ 2 ≤ n := by
  have eq : (wrap r (first k)).discard = wrap (r+1) (first k) := by
    rw [Term.discard, shift, wrapRen _ (firstRen k), wrap]
  rw [← eq, dupDiscard]
  exact ⟨And.left, fun le => ⟨le,
    wrapTypable ⟨[],_,by simp [Clean],projectionType k n⟩ (firstRen k) r⟩⟩

theorem returningTrace (k : Nat) : TwoRoots (.app dup (first k)) (outcome k) := by
  have h := delayFinal 0 k
  have v : Final (first k) := h.lam
  refine ⟨_, duplicateRoot v, ?_, wrapFinal v k⟩
  have q := onlyBeta h v
  rw [substDelay 0 k _ (j := k) rfl] at q
  exact q

theorem ignoringTrace (k : Nat) :
    TwoRoots (.app dup (outcome k).discard) (outcome k) := by
  have s : (outcome k).shift = outcome k := wrapRen _ (firstRen k) _ _
  have a : Final (outcome k) := wrapFinal (delayFinal 0 k).lam k
  have h : Final (outcome k).shift := s.symm ▸ a
  refine ⟨_,duplicateRoot h.lam,?_,a⟩
  have q := onlyBeta h h.lam
  rw [eraseArgument] at q
  exact q

/-- The two complete address traces and final terms agree. The thresholds
are k+2 and 2. k counts the ignored arguments after the first. -/
theorem traceGap (k n : Nat) :
    let a := Term.app dup (first k)
    let b := Term.app dup (outcome k).discard
    TwoRoots a (outcome k) ∧ TwoRoots b (outcome k) ∧
    (Typable n a ↔ k+2 ≤ n) ∧ (Typable n b ↔ 2 ≤ n) := by
  exact ⟨returningTrace k,ignoringTrace k,projectionOrder k n,
    (dupDiscard _ _).trans ⟨And.left,fun le => ⟨le,outcomeAny _ _⟩⟩⟩

/-- Even at a single fixed order, accepting both or neither on these
indistinguishable inputs cannot possibly be exact. -/
theorem noTraceTest (le : 2 ≤ n) :
    ¬ ∃ P : Term → Prop, (∀ t, P t ↔ Typable n t) ∧
        ∀ a b z, TwoRoots a z → TwoRoots b z → (P a ↔ P b) := by
  rintro ⟨P,h,w⟩
  obtain ⟨r,i,x,y⟩ := traceGap n n
  have q := (h _).mp ((w _ _ _ r i).mpr ((h _).mpr (y.mpr le)))
  have := x.mp q
  omega

end FrontierResearch
