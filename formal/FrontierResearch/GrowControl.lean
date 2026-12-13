import FrontierResearch.GrowStep
import FrontierResearch.TransferBoundMask

namespace FrontierResearch.Grow
open Term Relay Switch Prefix Redirect

theorem returns (k : Nat) (v : Term) : Run (.app (first k) v) (Used.ignore k v) := by
  have e : (delay 0 k).subst (single v) = Used.ignore k v := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Column.delayEq,ih]; rfl
  rw [← e]
  exact .one .root

/-- Dropping just the threshold for a one-argument observation
would justify a transfer from a passing term to a failing one. -/
theorem oneLess (k : Nat) :
    ∃ t u v s a b, (start 0 k).shift = .app (.lam t) s ∧
      arity s = k+1 ∧ Observe 0 s.shift 0 t a ∧ Run a b ∧ k+2 ≤ arity b+1 ∧
      Source 0 1 0 id t v ∧ Target 0 k 0 1 v t u ∧
      Typable (k+2) (start 0 k) ∧ ¬ Typable (k+2) (.app (.lam u) s) := by
  let t := Term.app (.app (.var 2) (.app (.var 0) dup.discard))
    (.app dup (.app (trail k (.app (.var 0) ident)) ident))
  refine ⟨t,altered 0 k,copied 0,first k,_,_,?_,arityFirst k,?_,returns k dup.discard,
    ?_,?_,?_,success 0 k,failure 0 k _⟩
  · unfold start shift testBody
    simp only [ren,trailRen,wrapRen _ (firstRen k)]
    rfl
  · rw [shift,firstRen]
    exact .fn (.arg (.here .one))
  · rw [TransferBound.ignoreArity,show arity dup.discard = 2 from rfl]
    omega
  · exact .fn (.arg (.here .one))
  · exact .arg (.arg (.fn (.here (withTrail (extra 0 ident) k))))

/-- At the allowed threshold a self-call of a projection
certifies twice its own syntactic arity. -/
theorem doubled (k : Nat) :
    Bound (k+2) (first (k+1)) (.app (.var 0) (first (k+1))) (2*(k+2)) := by
  refine .probe (j := 0) (.start (.refl _) (by rw [arityFirst]; omega))
    ?_ (returns (k+1) (first (k+1))) ?_
  · rw [shift,firstRen]; exact .here .one
  · rw [TransferBound.ignoreArity,arityFirst]; omega

end FrontierResearch.Grow
