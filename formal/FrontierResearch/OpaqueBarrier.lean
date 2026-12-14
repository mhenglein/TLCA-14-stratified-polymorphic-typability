import FrontierResearch.BlotFree
import FrontierResearch.OpaqueGeneric

namespace FrontierResearch.Opaque
open Term Buried

def Bounded (r : Rule → Prop) (k : Nat) := ∀ p, r p → p.width ≤ k

theorem projection (n k : Nat) : Typable n (first k) :=
  ⟨[],_,by simp [Clean],small k⟩

theorem diagonal (n k : Nat) : Typable n (.app (first k) (first k)) :=
  ⟨[],_,by simp [Clean],.app (large k) (small k)⟩

/-- Even a nonlinear scheme cannot use a repeated hole here. Equal
operands already give a positive instance. -/
theorem bypass (ok : Admits n copy r) (pos : 1 ≤ n) (bound : Bounded r k)
    (g : r ⟨f,a,y⟩) (e : f.subst σ = .lam b) (q : a.subst σ = first k)
    (d : k < reach 0 b) (l : Typable n (.lam b))
    (fail : ¬ Typable n (.app (.lam b) (first k))) : Typable n (y.subst σ) := by
  have s : max (extent f) (extent a) ≤ k := bound _ g
  obtain ⟨sf,sa⟩ := Nat.max_le.mp s
  obtain ⟨i,rfl⟩ := lambdaHole e (Nat.lt_of_le_of_lt sf d)
  unfold first at q
  obtain ⟨j,rfl⟩ := lambdaHole q (by rw [oneLink]; omega)
  change σ i = .lam b at e
  change σ j = first k at q
  have ne : i ≠ j := by
    rintro rfl
    exact fail (by rw [← e,q]; exact diagonal _ _)
  exact generic ok pos g ne e (by rwa [e]) (by rw [q]; exact projection _ _)

theorem eraseImages (t : Term) (h : ∀ i, i < d → σ i = .var i) :
    Blot.Thin d (t.subst σ) t := by
  induction t generalizing d σ with
  | var i =>
    by_cases l : i < d
    · rw [subst,h _ l]; exact .var
    · exact .hole (by omega)
  | app f a l r => exact .app (l h) (r h)
  | lam t ih =>
    refine .lam (ih (σ := liftTerms σ) ?_)
    intro i e
    cases i with
    | zero => rfl
    | succ i => rw [liftTerms,h i (by omega)]; rfl

theorem split (p : Step copy r (.app f a) u) :
    (∃ b, f = .lam b ∧ u = b.subst (single a)) ∨
    (∃ b d, f = .lam b ∧ SomeUses 0 a.shift b d ∧ u = .app (.lam d) a) ∨
    (∃ g, Step copy r f g ∧ u = .app g a) ∨
    (∃ c, Step copy r a c ∧ u = .app f c) ∨
    (∃ x y z σ, r ⟨x,y,z⟩ ∧ x.subst σ = f ∧ y.subst σ = a ∧ u = z.subst σ) := by
  cases p with
  | beta => exact .inl ⟨_,rfl,rfl⟩
  | select _ s => exact .inr (.inl ⟨_,_,rfl,s,rfl⟩)
  | fn s => exact .inr (.inr (.inl ⟨_,s,rfl⟩))
  | arg s => exact .inr (.inr (.inr (.inl ⟨_,s,rfl⟩)))
  | applyRule h σ => exact .inr (.inr (.inr (.inr ⟨_,_,_,σ,h,rfl,rfl,rfl⟩)))

/-- Lift termination of the contractum. Body steps descend in its
accessibility proof. Selective steps descend in the pending count. -/
theorem liftStop (ok : Admits n copy r) (pos : 1 ≤ n) (bound : Bounded r k)
    (typed : Typable n v) (s : Stops copy r v) (p : Cover k b)
    (e : b.subst (single (first k)) = v) :
    Stops copy r (.app (.lam b) (first k)) := by
  induction s generalizing b with
  | intro v smaller outer =>
    generalize count : uses 0 b = j
    induction j using Nat.strongRecOn generalizing b with
    | ind j innerIH =>
      by_cases good : Typable n (.app (.lam b) (first k))
      · exact ok.stops good
      have ready := typed
      rw [← e] at ready
      have live : 0 < uses 0 b :=
        Nat.pos_of_ne_zero (fun h => good (vacuous h ready))
      have d : k < reach 0 b := by simpa using distance p live
      refine Acc.intro _ ?_
      intro u step
      rcases split step with ⟨_,eq,rfl⟩ | ⟨_,_,eq,h,rfl⟩ | ⟨_,h,rfl⟩ |
        ⟨_,h,_⟩ | ⟨_,_,_,_,h,a,c,rfl⟩
      · cases eq
        rw [e]
        exact Acc.intro v smaller
      · cases eq
        rw [shift,firstRen] at h
        obtain ⟨same,less⟩ := consumes h (σ := single (first k)) rfl
        exact innerIH _ (Nat.lt_of_lt_of_le less (Nat.le_of_eq count)) (retained p h) (same.trans e) rfl
      · cases h with
        | under m =>
          have a := m.map (single (first k))
          rw [e] at a
          exact outer _ a (ok.forward typed a) (insideCover p m) rfl
      · exact (noProjection h).elim
      · have l := (abstractBody pos).mpr (Blot.thin pos ready (eraseImages b (by simp)))
        exact ok.stops (bypass ok pos bound h a c d l good)

end FrontierResearch.Opaque
