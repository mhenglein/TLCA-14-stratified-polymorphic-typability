import FrontierResearch.ShellLimit

namespace FrontierResearch.Shell
open Term Hide

abbrev Reduction := Term → Term → Prop

def SN (R : Reduction) (t : Term) := Acc (fun u v => R v u) t

/-- Test all closed pairs. For steps with open endpoints the experiment
may use or omit any of the original steps. -/
structure Policy (R Q : Reduction) : Prop where
  sound : ∀ {t u}, Q t u → R t u
  full : ∀ {t u}, Scoped 0 t → Scoped 0 u → R t u → Q t u

def ExactClosed (n : Nat) (Q : Reduction) :=
  ∀ t, Scoped 0 t → (Typable n t ↔ SN Q t)

def closedOnly (R : Reduction) (t u : Term) :=
  Scoped 0 t ∧ Scoped 0 u ∧ R t u

theorem allSteps (R : Reduction) : Policy R R := ⟨id,fun _ _ => id⟩

theorem closedSteps (R : Reduction) : Policy R (closedOnly R) :=
  ⟨fun h => h.2.2,fun t u p => ⟨t,u,p⟩⟩

theorem restrictSN (policy : Policy R Q) (h : SN R t) : SN Q t := by
  induction h with
  | intro _ _ ih => exact Acc.intro _ (fun u p => ih u (policy.sound p))

theorem wrappedTypeIff (pos : 1 ≤ n) (d t) :
    Typable n (wrap d t) ↔ Typable n t := by
  induction d with
  | zero => exact Iff.rfl
  | succ _ ih => exact (abstractBody pos).trans ih

theorem enoughSlots (h : slots t ≤ d) : Scoped 0 (wrap d t) := by
  suffices ∀ i k, slots t ≤ i+k → Scoped i (wrap k t) from this 0 d (by simpa)
  intro i k
  induction k generalizing i with
  | zero => exact (scopedIff _).mpr
  | succ _ ih => exact fun l => ih (i+1) (by omega)

theorem closeAll (t : Term) : Scoped 0 (t.subst (fun _ => ident)) :=
  ((scopedIff t).mpr (Nat.le_refl _)).sub (fun _ _ => Nat.zero_lt_one)

/-- Wrap the original term, then replace any remaining free variables
by I. Fresh slots introduced later are covered by this same map. -/
def image (d : Nat) (t : Term) := (wrap d t).subst (fun _ => ident)

theorem reflectSN {R Q : Reduction} (policy : Policy R Q)
    (maps : ∀ {t u}, R t u → R (image d t) (image d u))
    (s : SN Q (image d t)) : SN R t := by
  generalize e : image d t = v at s
  induction s generalizing t with
  | intro v _ ih =>
    refine Acc.intro _ ?_
    intro u p
    have q := policy.full (closeAll _) (closeAll _) (maps p)
    unfold image at e
    rw [e] at q
    exact ih _ q rfl

/-- Closed exactness supplies both open hypotheses. A separate
finite wrapping depth can be chosen for each edge. -/
theorem transfer {R Q : Reduction} (pos : 1 ≤ n) (policy : Policy R Q)
    (under : ∀ {t u}, R t u → ∀ d, R (wrap d t) (wrap d u))
    (sub : ∀ {t u}, R t u → ∀ σ, R (t.subst σ) (u.subst σ))
    (test : ExactClosed n Q) :
    (∀ t, Typable n t → SN R t) ∧ (∀ t u, Typable n t → R t u → Typable n u) := by
  constructor
  · intro t h
    have a := sealScoped t
    have e : image (slots t) t = closeSlots t := a.keepSub (by simp)
    apply reflectSN (d := slots t) policy (fun p => sub (under p _) _)
    rw [e]
    exact (test _ a).mp ((sealIff pos _).mpr h)
  · intro t u h p
    let d := max (slots t) (slots u)
    have a : Scoped 0 (wrap d t) := enoughSlots (Nat.le_max_left ..)
    have b : Scoped 0 (wrap d u) := enoughSlots (Nat.le_max_right ..)
    have s := (test _ a).mp ((wrappedTypeIff pos _ _).mpr h)
    exact (wrappedTypeIff pos _ _).mp ((test _ b).mpr (s.inv (policy.full a b (under p d))))

theorem necessaryClosed (pos : 2 ≤ n) (policy : Policy (Step c r) Q)
    (test : ExactClosed n Q) (j) (le : n ≤ k+1) : Catches r j k := by
  obtain ⟨s,p⟩ := transfer (by omega) policy Step.wrapped Step.map test
  have ok : Admits n c r := ⟨fun h => s _ h,fun h e => p _ _ h e⟩
  apply Classical.byContradiction
  intro gap
  obtain ⟨a,l,v⟩ := missed pos ok le gap
  exact l ((test _ a).mpr (restrictSN policy v))

theorem impossibleClosed (pos : 2 ≤ n) (policy : Policy (Step c r) Q) (h : Bounded r b) :
    ¬ ExactClosed n Q := by
  intro test
  exact beyond (j := b+1) (k := n+b+1) h (by omega) (by omega)
    (necessaryClosed pos policy test _ (by omega))

theorem noFiniteClosed (pos : 2 ≤ n) (c : Bool) (rs : List (Term × Term))
    (policy : Policy (Step c (fun p => p ∈ rs)) Q) : ¬ ExactClosed n Q := by
  obtain ⟨_,h⟩ := boundedList rs
  exact impossibleClosed pos policy h

end FrontierResearch.Shell
