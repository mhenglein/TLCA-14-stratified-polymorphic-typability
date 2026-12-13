import FrontierResearch.Hidden

namespace FrontierResearch.Binding
open Term Switch

def receiver (k j : Nat) :=
  Term.lam (.app (Switch.trail j (.app (.var 0) dup)) (first k))

def U (i j : Nat) := wrap (j+1) (.app (.var i) (.var j))
def V (i j : Nat) := wrap (j+1) (.app (.var j) (.var i))

/-- Lift a substitution through r abstractions. -/
def under : Nat → (Nat → Term) → Nat → Term
  | 0, σ => σ
  | r+1, σ => liftTerms (under r σ)

theorem below (q : i < r) (σ : Nat → Term) : under r σ i = .var i := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    cases i with
    | zero => rfl
    | succ i => rw [under,liftTerms,ih (by omega)]; rfl

theorem atSlot (r : Nat) (c : Scoped 0 t) : under r (single t) r = t := by
  induction r with
  | zero => rfl
  | succ r ih => rw [under,liftTerms,ih,shift,c.keepRen (by simp)]

theorem wrapSub (r : Nat) (t : Term) (σ : Nat → Term) :
    (wrap r t).subst σ = wrap r (t.subst (under r σ)) := by
  have lift (k : Nat) (σ : Nat → Term) : under k (liftTerms σ) = liftTerms (under k σ) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [under,ih]; rfl
  induction r generalizing σ with
  | zero => rfl
  | succ r ih => rw [wrap,subst,ih,lift]; rfl

/-- Feed I to each binder of a block of r lambdas. -/
def feed : Nat → Term → Term
  | 0, t => t
  | r+1, t => feed r (t.subst (under r (single ident)))

theorem feeding (r : Nat) (t : Term) : Steps r (trail r (wrap r t)) (feed r t) := by
  induction r generalizing t with
  | zero => exact .nil
  | succ r ih =>
    have b := Beta.root (b := wrap r t) (u := ident)
    rw [wrapSub] at b
    obtain ⟨_,s⟩ := trailStep r b
    exact .cons s (ih _)

theorem feedClosed (r : Nat) (c : Scoped 0 t) : feed r t = t := by
  induction r with
  | zero => rfl
  | succ r ih => rw [feed,c.keepSub (by simp),ih]

theorem feedApp (r : Nat) (t u : Term) :
    feed r (.app t u) = .app (feed r t) (feed r u) := by
  induction r generalizing t u with
  | zero => rfl
  | succ r ih => rw [feed,subst,ih]; rfl

theorem feedVar (q : i < j) : feed j (.var i) = ident := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [feed,subst]
    by_cases e : i = j
    · subst i
      have c : Scoped 0 ident := Nat.zero_lt_one
      rw [atSlot _ c,feedClosed _ c]
    · rw [below (show i < j by omega),ih (by omega)]

theorem onLeft (s : Steps r t u) (a : Term) : Steps r (.app t a) (.app u a) := by
  induction s with
  | nil => exact .nil
  | cons b _ ih => exact .cons (.fn b) ih

theorem bad (lt : i < j) (h : Typable n (.app (receiver k j) (U i j))) : k+2 ≤ n := by
  have cd : Scoped 0 dup := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  have a := h.step .root
  rw [subst,trailSub,(Silent.firstScoped k).keepSub (by simp)] at a
  have b := Beta.root (b := wrap j (.app (.var i) (.var j))) (u := dup)
  rw [wrapSub,subst,subst,subst,below lt,atSlot _ cd] at b
  obtain ⟨_,s⟩ := trailStep j b
  have path := feeding j (.app (.var i) dup)
  rw [feedApp,feedVar lt,feedClosed _ cd] at path
  have d := (a.step (.fn s)).steps (onLeft path (first k))
  exact (projectionOrder k n).mp (d.step (.fn .root))

end FrontierResearch.Binding
