import FrontierResearch.PaddingCollapse

namespace FrontierResearch.Padding
open Term Hide Switch Relay Distribute Redirect

def exposed (k : Nat) (t : Term) :=
  Term.app (.lam (useTwice k t (.app (delayed 0) ident))) (Computed.supplier k)

/-- Two ordinary contractions, one at each site of the copied binder. -/
theorem uncover (k : Nat) (t : Term) : Run (exposed k t) (Computed.program k t) := by
  have r : Run (.app (delayed 0) ident) (.var 0) := .one .root
  have along {a b : Term} (p : Run a b) : Run (trail k a) (trail k b) := by
    induction k generalizing a b with
    | zero => exact p
    | succ _ ih => exact ih p.fn
  have q := along (r.fn (v := dummy.discard))
  exact ((q.fn (v := ident)).fn.trans (r.fn (v := (payload t).discard)).arg).lam.fn

theorem payloadRun (t : Term) :
    Run (.app (payload t) ident) (.lam (.lam (.app (.var 0) (closeSlots t)))) := by
  have p := undoSplit (sealedAt t 2) (σ := liftTerms (liftTerms (single ident))) rfl
    (fun j z => by match j with | 0 | 1 => rfl | _+2 => omega)
  exact (Run.one Beta.root).trans (p.arg.lam.lam)

theorem release (k : Nat) (t : Term) :
    ∃ w, Run (Computed.target k (payload t).discard) w ∧ Inside t w := by
  have inner : Inside t (closeSlots t) := by
    unfold closeSlots
    generalize slots t = j
    induction j with
    | zero => exact .here
    | succ _ ih => exact ih.body
  have e := Run.one (Beta.root (b := (payload t).shift) (u := ident))
  rw [eraseArgument] at e
  have r := (Computed.delivers k (payload t).discard (.var 0)).fn (v := ident)
  have endRun := (r.trans e.fn).trans (payloadRun t)
  let σ := single (Computed.supplier k)
  have first : Run (Computed.target k (payload t).discard)
      ((Term.app (.app (feed 0 1 (payload t).discard k) ident)
        (.app (.var 0) (payload t).discard)).subst σ) := .one .root
  rw [subst,subst,fed,(saved t).keepSub (by simp)] at first
  exact ⟨_,first.trans endRun.fn,inner.arg.body.body.fn⟩

/-- The distribution is followed by ordinary steps, one redirection,
and ordinary steps exposing the exact input, including any free slots. -/
theorem route (le : n ≤ k+1) (t : Term) :
    Spread (body k t) (useTwice k t (.app (delayed 0) ident)) ∧
    Run (exposed k t) (Computed.program k t) ∧
    Step n (Computed.program k t) (Computed.target k (payload t).discard) ∧
    ∃ w, Run (Computed.target k (payload t).discard) w ∧ Inside t w :=
  ⟨spread k t,uncover k t,Computed.act le (saved t) (Nat.zero_lt_succ _),release k t⟩

/-- At k=n-1 the old moves with arbitrary sound exits fail to expose
the loop. The displayed route above reaches it literally. -/
theorem stronger (pos : 2 ≤ n) (safe : ∀ t, Typable n t → ¬ later t) :
    ∃ t u v w,
      ¬ Typable n t ∧ ¬ Blot.Detect n (fun _ _ => False) later t ∧
      Only.SameAt n t u ∧ Run u v ∧ Step n v w ∧
      ∃ z, Run w z ∧ Inside (.app dup dup) z := by
  obtain ⟨a,b⟩ := blind pos safe
  obtain ⟨p,r,l,z⟩ := route (n := n) (k := n-1) (by omega) (.app dup dup)
  exact ⟨_,_,_,_,a,b,distribute pos p (Computed.supplier _),r,l,z⟩

/-- At the first nontrivial order, check an open term with four
skipped slots and one closed loop. The same loop image passes at three. -/
theorem boundary :
    Typable 2 (program 1 (.var 4)) ∧
    ¬ Typable 2 (program 1 (.app dup dup)) ∧
    Typable 3 (program 1 (.app dup dup)) := by
  have v : Scoped 5 (.var 4) := Nat.lt_succ_self 4
  refine ⟨(spectrum (by decide : 2 ≤ 2) (by decide : 1 ≤ 1) _).mpr
    (.inl (monotone (by decide) (normalOne (normalAt .var v)))),?_,?_⟩
  · rw [spectrum (by decide) (by decide)]
    exact fun h => h.elim (noLoop 2) (by decide)
  · exact (spectrum (by decide) (by decide) _).mpr (.inr (by decide))

end FrontierResearch.Padding
