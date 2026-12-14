import FrontierResearch.SmallBoundaryEdge

namespace FrontierResearch.SmallBoundary
open Term Ty Shell Switch SmallCalls

/-- Even if every call receives *all* its inputs, the sharing
constraint at and below the supplier's arity can still be visible. -/
def arms (k : Nat) (u v : Term) : Term :=
  .app (.app (.var 1) (trail k (.app (.var 0) u.shift)))
    (.app dup.shift (trail k (.app (.var 0) v.shift)))

def out (k : Nat) (u v : Term) : Term :=
  .app (.app (.var 0) (trail k (hold k u))) (.app dup (trail k (hold k v)))

theorem fullHit (k : Nat) (t : Term) :
    Inline k 0 Nat.pred (trail k (.app (.var 0) t.shift)) (trail k (hold k t)) := by
  rw [← notationEq,← notationEq]
  exact .hit (by omega) (by omega) (shifted k t)
    (fun _ => .lam (.var (h := 0) (by decide)))

theorem full (k : Nat) (u v : Term) : Inline k 0 Nat.pred (arms k u v) (out k u v) :=
  .app (.app (.var (h := 1) (by decide)) (fullHit k u))
    (.app (shifted k dup) (fullHit k v))

theorem swap (le : n ≤ k+1) :
    SwapStep n (.app (.lam (arms k u v)) (first k))
      (.app (.lam (arms k v u)) (first k)) :=
  .root le (.both (.right (trailRoute k .atCall)) (.right (trailRoute k .atCall)))

theorem extractSecond (p : Typable n (.app (.lam (arms k u v)) (first k))) :
    Typable n (.app dup v) := by
  have h := (p.step .root).argument
  change Typable n ((Term.app dup.shift (trail k (.app (.var 0) v.shift))).subst
    (single (first k))) at h
  rw [subst,eraseArgument,trailSub,subst,eraseArgument] at h
  exact h.steps (Relay.deliver k v).arg.choose_spec

theorem returned (k : Nat) (d : Deriv n Γ t a) (c : Clean (.scope 0) Γ) :
    Deriv n Γ (trail k (hold k t)) a := by
  have f := typeHold k d c (selectorClosed 0)
  suffices ∀ (l : Nat) v, Deriv n Γ v (arrows (selector 0) l a) →
      Deriv n Γ (trail l v) a from this k _ f
  intro l
  induction l with
  | zero => exact fun _ z => z
  | succ _ ih => exact fun _ z => ih _ (.app z (anywhere 0 n Γ))

/-- The two transformed calls need no shared first input. -/
theorem split (pos : 2 ≤ n) (k : Nat) (r : Typable n u) (s : Typable n (.app dup v)) :
    Typable n (out k u v) := by
  apply (freeCalls (by omega : 1 ≤ n) 0 [.app dup (trail k (hold k v)),trail k (hold k u)]).mpr
  intro t h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · obtain ⟨_,_,c,d⟩ := s
    obtain ⟨_,_,f,w⟩ := appParts d
    exact ⟨_,_,c,.app f (returned k w c)⟩
  · obtain ⟨_,_,c,d⟩ := r
    exact ⟨_,_,c,returned k d c⟩

theorem sharpFull (pos : 2 ≤ n) (k : Nat) :
    Typable n (out k (first k) ident) ∧
    (Typable n (.app (.lam (arms k (first k) ident)) (first k)) ↔ k+2 ≤ n) := by
  have ok := split pos k (u := first k) ⟨[],_,by simp [Clean],projectionType k n⟩
    (monotone pos orderTwo)
  refine ⟨ok,?_,fun h => (SmallCalls.exact (full k _ _) h .hole).mpr ok⟩
  intro d
  by_cases l : n ≤ k+1
  · exact (projectionOrder k n).mp (extractSecond (d.swap (swap l)))
  · omega

end FrontierResearch.SmallBoundary
