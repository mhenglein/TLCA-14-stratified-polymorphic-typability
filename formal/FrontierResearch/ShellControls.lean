import FrontierResearch.ShellClosed

namespace FrontierResearch.Shell
open Term

/-- The earlier bounded-distance result also applies to closed tests,
including at order one and for unbounded strings of unused parameters. -/
theorem earlierClosed (pos : 1 ≤ n) (policy : Policy (Opaque.Step c r) Q)
    (h : Opaque.Bounded r b) : ¬ ExactClosed n Q := by
  intro test
  have lift {t u} (p : Opaque.Step c r t u) (d) :
      Opaque.Step c r (wrap d t) (wrap d u) := by
    induction d with
    | zero => exact p
    | succ _ ih => exact .under ih
  obtain ⟨s,p⟩ := transfer pos policy lift Opaque.Step.map test
  have ok : Opaque.Admits n c r := ⟨fun g => s _ g,fun g e => p _ _ g e⟩
  have bound : Opaque.Bounded r (max b n) :=
    fun t l => Nat.le_trans (h t l) (Nat.le_max_left ..)
  obtain ⟨a,l,v⟩ := Opaque.falsePositive pos ok bound (by omega)
  exact l ((test _ a).mpr (restrictSN policy v))

theorem copyDelay (i j k : Nat) :
    Opaque.SomeUses i (first k) (delay i j) (hold j (first k)) := by
  induction j generalizing i with
  | zero => exact .hit
  | succ j ih =>
    rw [delay,hold,Term.discard]
    have v : hold j (first k) = wrap j (first k) :=
      (held 0 j (single (first k))).symm.trans (substDelay _ _ _ rfl)
    apply Opaque.SomeUses.under
    rw [shift,firstRen,v,wrapRen _ (firstRen k),← v]
    exact ih _

/-- A genuine one-sided step at every depth. -/
theorem exampleStep (j k : Nat) (r : Term × Term → Prop) :
    ∃ u, Step true r (challenge j k) u ∧ Typable 0 u := by
  have p : Opaque.SomeUses 0 (first k).shift (inside j)
      (.app (.var 0) (hold j (first k))) := by
    rw [shift,firstRen]
    exact .arg (copyDelay _ _ _)
  exact ⟨_,.inl (.select rfl p),selection p⟩

theorem emptyHit (h : Hit (fun _ => False) t u) : False := by
  induction h with
  | use => contradiction
  | under _ ih | fn _ ih | arg _ ih => exact ih

theorem ordinary (n : Nat) (c : Bool) :
    Typable n (.app ident ident) ∧ Stops c (fun _ => False) (.app ident ident) := by
  have p : Policy (Opaque.Step c (fun _ => False)) (Step c (fun _ => False)) :=
    ⟨fun s => s.resolve_right emptyHit,fun _ _ => Or.inl⟩
  exact ⟨redex _,restrictSN p (Opaque.ordinary c n).2⟩

theorem loop (h : Step c r t t) : ¬ Stops c r t := by
  intro s
  induction s with
  | intro _ _ ih => exact ih _ h h

theorem negative (c : Bool) (r : Term × Term → Prop) :
    ¬ Stops c r (.app dup dup) :=
  loop (.inl (.beta (b := .app (.var 0) (.var 0)) (a := dup)))

/-- Meeting every literal-pattern requirement is far from sufficient.
An unrestricted family can loop directly on the projection operand. -/
def repeatProjection (n : Nat) (p : Term × Term) :=
  ∃ k, n ≤ k+1 ∧ p = (first k,first k)

theorem covers (le : n ≤ k+1) (j : Nat) : Catches (repeatProjection n) j k :=
  .inr (.inl ⟨_,k,le,rfl⟩)

theorem outside (le : n ≤ k+1) (c : Bool) :
    Typable n (first k) ∧ ¬ Stops c (repeatProjection n) (first k) := by
  refine ⟨Opaque.projection _ _,loop (.inr ?_)⟩
  have p := Hit.use (r := repeatProjection n) (a := first k) (b := first k)
    ⟨k,le,rfl⟩ Term.var
  rwa [(Silent.firstScoped k).keepSub (by simp)] at p

end FrontierResearch.Shell
