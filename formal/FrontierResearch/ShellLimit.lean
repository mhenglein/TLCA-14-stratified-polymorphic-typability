import FrontierResearch.ShellCopies

namespace FrontierResearch.Shell
open Term

/-- Missing even one pair yields a closed false positive, provided
the reduction preserves membership and terminates on members. -/
theorem missed (pos : 2 ≤ n) (ok : Admits n c r) (le : n ≤ k+1)
    (gap : ¬ Catches r j k) :
    Scoped 0 (challenge j k) ∧ ¬ Typable n (challenge j k) ∧ Stops c r (challenge j k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' pos
  refine ⟨closed j k,failure le j,Acc.intro _ ?_⟩
  intro u h
  rcases h with b | ordinary
  · exact ok.stops (monotone (Nat.zero_le _) (passes b))
  · exact (gap (mustMatch ok ordinary)).elim

theorem necessary (pos : 2 ≤ n) (test : ∀ t, Typable n t ↔ Stops c r t)
    (j) (le : n ≤ k+1) : Catches r j k := by
  have ok : Admits n c r := ⟨fun h => (test _).mp h,
    fun h p => (test _).mpr (((test _).mp h).inv p)⟩
  apply Classical.byContradiction
  intro gap
  have w := missed pos ok le gap
  exact w.2.1 ((test _).mpr w.2.2)

/-- Only the lengths of consecutive lambda prefixes matter. -/
def span : Term → Nat
  | .var _ => 0
  | .app f a => max (span f) (span a)
  | .lam t => max (arity (.lam t)) (span t)

def Bounded (r : Term × Term → Prop) (b : Nat) :=
  ∀ x, r x → span x.1 ≤ b

theorem longDelay (i j : Nat) : j ≤ span (delay i j) := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    have h := delayArity i (j+1)
    rw [delay,span]
    exact Nat.le_trans (Nat.le_of_eq h.symm) (Nat.le_max_left ..)

theorem longReceiver (j : Nat) : j ≤ span (receiver j) := by
  have p := longDelay 0 j
  rw [receiver,span,inside,span]
  exact Nat.le_trans p (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))

theorem longFirst (k : Nat) : k ≤ span (first k) := by
  rw [first,span]
  exact Nat.le_trans (longDelay _ _) (Nat.le_max_right ..)

theorem beyond (h : Bounded r b) (bj : b < j) (bk : b < k) : ¬ Catches r j k := by
  have x {t} (g : Named r t) : span t ≤ b := by
    obtain ⟨u,a⟩ := g
    exact h _ a
  have y := longReceiver j
  have z := longFirst k
  intro g
  rcases g with g | g | g | ⟨i,g⟩ | ⟨i,g⟩ | ⟨i,g⟩
  · have := x g; omega
  · have := x g; omega
  · have p := x g; rw [challenge,span] at p; omega
  · have p := x g; rw [span] at p; omega
  · have p := x g; rw [span] at p; omega
  · have p := x g; rw [span] at p; have := longDelay i j; omega

theorem impossible (pos : 2 ≤ n) (c : Bool) (h : Bounded r b) :
    ¬ (∀ t, Typable n t ↔ Stops c r t) := by
  intro test
  exact beyond (j := b+1) (k := n+b+1) h (by omega) (by omega)
    (necessary pos test _ (by omega))

theorem boundedList (rs : List (Term × Term)) :
    ∃ b, Bounded (fun p => p ∈ rs) b := by
  induction rs with
  | nil => exact ⟨0,by intro p h; cases h⟩
  | cons p rs ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max (span p.1) b,?_⟩
    intro x g
    rcases List.mem_cons.mp g with rfl | e
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (h _ e) (Nat.le_max_right ..)

/-- No finite family of ordinary schemes works, whatever the roots. -/
theorem noFinite (pos : 2 ≤ n) (c : Bool) (rs : List (Term × Term)) :
    ¬ (∀ t, Typable n t ↔ Stops c (fun p => p ∈ rs) t) := by
  obtain ⟨_,h⟩ := boundedList rs
  exact impossible pos c h

end FrontierResearch.Shell
