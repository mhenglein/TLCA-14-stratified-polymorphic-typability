import FrontierResearch.Drop
import FrontierResearch.Silent

namespace FrontierResearch.Only
open Term Relay Switch

/-- k counts the ignored arguments after the second. -/
def arrange (k : Nat) (b u : Term) :=
  Term.app (.lam (dropCall k (copies (k+1) b u) (.app (.var 0) u.shift))) (first (k+1))

/-- Traverse the original term, without visiting the code that is inserted. -/
def compile (k : Nat) : Term → Term
  | .var i => .var i
  | .lam b => .lam (compile k b)
  | .app (.lam b) u => arrange k (compile k b) (compile k u)
  | .app f u => .app (compile k f) (compile k u)

def Lambda : Term → Prop
  | .lam _ => True
  | _ => False

/-- At this node and under every child, any abstraction in function
position has the same literal projection for its immediate argument. -/
def Fixed (k : Nat) : Term → Prop
  | .var _ => True
  | .lam t => Fixed k t
  | .app f u => Fixed k f ∧ Fixed k u ∧ (Lambda f → u = first (k+1))

theorem Fixed.atRedex (d : Fixed k t) (s : Inside (.app (.lam b) u) t) :
    u = first (k+1) := by
  induction s with
  | here => exact d.2.2 True.intro
  | body _ ih => exact ih d
  | fn _ ih => exact ih d.1
  | arg _ ih => exact ih d.2.1

theorem delayFixed (k i j : Nat) : Fixed k (delay i j) := by
  induction j generalizing i with
  | zero => trivial
  | succ _ ih => exact ih (i+1)

theorem lambdaRen (t : Term) (ρ : Nat → Nat) : Lambda (t.ren ρ) ↔ Lambda t := by
  cases t <;> exact Iff.rfl

theorem Fixed.rename (d : Fixed k t) (ρ : Nat → Nat) : Fixed k (t.ren ρ) := by
  induction t generalizing ρ with
  | var => trivial
  | lam _ ih => exact ih d (liftIndex ρ)
  | app f u l r =>
    refine ⟨l d.1 ρ,r d.2.1 ρ,fun a => ?_⟩
    rw [d.2.2 ((lambdaRen f ρ).mp a),firstRen]

theorem lambdaSub (t : Term) (p : ∀ i, ¬ Lambda (σ i)) (h : Lambda (t.subst σ)) :
    Lambda t := by
  cases t with
  | var i => exact (p i h).elim
  | lam => trivial
  | app => contradiction

theorem Fixed.sub (d : Fixed k t) (p : ∀ i, Fixed k (σ i) ∧ ¬ Lambda (σ i)) :
    Fixed k (t.subst σ) := by
  induction t generalizing σ with
  | var i => exact (p i).1
  | lam _ ih =>
    apply ih (σ := liftTerms σ) d
    intro i
    cases i with
    | zero => exact ⟨True.intro,id⟩
    | succ i =>
      exact ⟨(p i).1.rename _,fun h => (p i).2 ((lambdaRen _ _).mp h)⟩
  | app f u l r =>
    refine ⟨l d.1 p,r d.2.1 p,fun a => ?_⟩
    rw [d.2.2 (lambdaSub f (σ := σ) (fun i => (p i).2) a)]
    exact (Silent.firstScoped _).keepSub (fun _ h => (Nat.not_lt_zero _ h).elim)

theorem plain (d : Fixed k t) (z : ¬ Lambda t) (p : Fixed k u) :
    Fixed k (.app t u) := ⟨d,p,fun h => (z h).elim⟩

theorem tailFixed (j : Nat) (d : Fixed k t) (z : ¬ Lambda t) :
    Fixed k (trail j t) ∧ ¬ Lambda (trail j t) := by
  induction j generalizing t with
  | zero => exact ⟨d,z⟩
  | succ _ ih => exact ih (plain d z (u := ident) True.intro) id

theorem dropFixed (a : Fixed k y) (b : Fixed k z) : Fixed k (dropCall k y z) :=
  ⟨(tailFixed k (plain (plain (t := .var 0) True.intro id (a.rename Nat.succ))
    id (b.rename Nat.succ)) id).1,delayFixed k 0 (k+1),fun _ => rfl⟩

theorem arrangeFixed (d : Fixed k b) (a : Fixed k u) : Fixed k (arrange k b u) := by
  have check := plain (t := .var 0) True.intro id (a.rename Nat.succ)
  have fed := tailFixed (k+1) check id
  refine ⟨dropFixed (d.sub (σ := keep (send (k+1) u)) ?_) check,
    delayFixed k 0 (k+1),fun _ => rfl⟩
  intro i
  cases i with
  | zero => exact fed
  | succ _ => exact ⟨True.intro,id⟩

theorem sameHead (k : Nat) (t : Term) : Lambda (compile k t) ↔ Lambda t := by
  cases t with
  | var | lam => exact Iff.rfl
  | app f _ => cases f <;> exact Iff.rfl

theorem restrict (k : Nat) (t : Term) : Fixed k (compile k t) := by
  induction t with
  | var => trivial
  | lam _ ih => exact ih
  | app f u l r =>
    by_cases z : Lambda f
    · cases f with
      | lam b => exact arrangeFixed (b := compile k b) l r
      | _ => contradiction
    · have d := plain l (fun p => z ((sameHead k f).mp p)) r
      cases f with
      | lam => exact (z True.intro).elim
      | _ => exact d

/-- The equivalence and congruence closure of ordinary beta paths. -/
inductive Convertible : Term → Term → Prop where
  | run : Run t u → Convertible t u
  | symm : Convertible t u → Convertible u t
  | trans : Convertible t u → Convertible u v → Convertible t v
  | lam : Convertible t u → Convertible (.lam t) (.lam u)
  | app : Convertible t u → Convertible v w → Convertible (.app t v) (.app u w)

def Preserves (n : Nat) (t u : Term) := SameAt n t u ∧ Convertible t u

theorem Preserves.refl (t : Term) : Preserves n t t :=
  ⟨.refl _,.run (.refl _)⟩

theorem Preserves.trans (d : Preserves n t u) (g : Preserves n u v) : Preserves n t v :=
  ⟨d.1.trans g.1,d.2.trans g.2⟩

theorem Preserves.app (d : Preserves n t u) (g : Preserves n v w) :
    Preserves n (.app t v) (.app u w) := ⟨d.1.app g.1,d.2.app g.2⟩

theorem Preserves.lam (d : Preserves n t u) : Preserves n (.lam t) (.lam u) :=
  ⟨d.1.lam,d.2.lam⟩

theorem arrangeExact (k : Nat) (b u : Term) :
    Preserves (k+2) (.app (.lam b) u) (arrange k b u) := by
  have pos : 2 ≤ k+2 := by omega
  have r : Preserves (k+2) (.app (.lam b) u) (pass (k+1) b u) :=
    ⟨fun c => ((Move.hold (Nat.le_refl (k+2))).inside c).iff pos,
      .trans (.run (.one .root)) (.symm (.run (execute _ _ _)))⟩
  have q (y z : Term) : Preserves (k+2) (.app y.discard z) (dropCall k y z) := by
    have e := Beta.root (b := y.shift) (u := z)
    rw [eraseArgument] at e
    exact ⟨dropSame pos k y z,.trans (.run (.one e)) (.symm (.run (runDrop k y z)))⟩
  exact r.trans ((q _ _).lam.app (.refl _))

theorem preserves (k : Nat) (t : Term) : Preserves (k+2) t (compile k t) := by
  induction t with
  | var => exact .refl _
  | lam _ h => exact h.lam
  | app f u l r =>
    cases f with
    | lam b => exact (l.app r).trans (arrangeExact k (compile k b) (compile k u))
    | _ => exact l.app r

/-- A single total program transformation. Every redex present in
the output takes the very same closed term. This does not restrict
redexes created by subsequent reductions. -/
theorem reduction (pos : 2 ≤ n) (t : Term) :
    (∀ b u, Inside (.app (.lam b) u) (compile (n-2) t) → u = first (n-1)) ∧
    Convertible t (compile (n-2) t) ∧
    (∀ c : Context, Typable n (c.fill t) ↔ Typable n (c.fill (compile (n-2) t))) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  exact ⟨fun _ _ s => (restrict k t).atRedex s,(preserves k t).2,(preserves k t).1⟩

theorem membership (pos : 2 ≤ n) (t : Term) :
    Typable n (compile (n-2) t) ↔ Typable n t :=
  ((reduction pos t).2.2 .hole).symm

theorem controls (pos : 2 ≤ n) :
    Typable n (compile (n-2) (.app dup ident)) ∧
    ¬ Typable n (compile (n-2) (.app dup (first (n-1)))) := by
  rw [membership pos,membership pos,projectionOrder]
  exact ⟨monotone pos orderTwo,by omega⟩

end FrontierResearch.Only
