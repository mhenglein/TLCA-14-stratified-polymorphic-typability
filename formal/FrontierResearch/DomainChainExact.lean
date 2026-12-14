import FrontierResearch.DomainChainIterate

namespace FrontierResearch.DomainChain
open Ty Term Hide Relay

theorem walk (k h : Nat) :
    Trace 0 (k+2+2*h) (.app (.var 0) (fold k h)) := by
  induction h with
  | zero => exact .last (delaySpec 0 k)
  | succ h ih =>
    rw [show k+2+2*(h+1) = k+2+2*h+2 by omega]
    exact .enter ih

theorem exact (k h n : Nat) :
    Typable n (.app dup (fold k h)) ↔ k+2+2*h ≤ n := by
  refine ⟨?_,upper⟩
  cases h with
  | zero => exact (projectionOrder k n).mp
  | succ h =>
    intro d
    have := limit .here (walk k h) d
    omega

theorem normal (k h : Nat) : Final (fold k h) ∧ Scoped 0 (fold k h) := by
  induction h with
  | zero => exact ⟨Silent.firstFinal k,Silent.firstScoped k⟩
  | succ h ih =>
    have r : Scoped 1 ((fold k h).ren id) := ih.2.ren (by simp)
    rw [renId] at r
    exact ⟨(Final.var.app ih.1 rfl).lam, Nat.zero_lt_one,r⟩

theorem noFree (s : Descent.Follow i j t) (z : Scoped i t) : j = 0 := by
  induction s with
  | stop => rfl
  | call | enter => exact (Nat.lt_irrefl _ z.1).elim
  | fn _ ih => exact ih z.1
  | arg _ ih => exact ih z.2
  | body _ ih => exact ih z

theorem delayCost (s : Descent.Follow b j (delay i k)) : j = 0 := by
  induction k generalizing i b j with
  | zero => cases s; rfl
  | succ k ih =>
    cases s with
    | stop => rfl
    | body t => exact ih t

theorem oldCost (s : Descent.Follow 0 j (.app (.var 0) (fold k h))) :
    j ≤ 2*h+2 := by
  induction h generalizing j with
  | zero =>
    cases s with
    | stop | call => decide
    | fn f => cases f; decide
    | arg f => rw [noFree f (Silent.firstScoped k)]; decide
    | enter f =>
      rw [delayCost f]
      decide
  | succ h ih =>
    cases s with
    | stop | call => omega
    | fn f => cases f; omega
    | arg f => rw [noFree f (normal k (h+1)).2]; omega
    | enter f => have := ih f; omega

theorem silent (pos : 2 ≤ n) (t : Term) (k h : Nat) :
    ¬ Recall.Alarm n t (fold k (h+1)) := by
  rintro ⟨_,_,_,b,_⟩
  have := Recall.small (normal _ _).1
    (show arity (fold k (h+1)) < n from Nat.lt_of_succ_le pos) b
  omega

/-- The root return test is silent, the square passes even at zero
and every earlier descent bound is met, but the shared term fails. -/
theorem gap (k h : Nat) :
    ¬ Recall.Alarm (2*h+4) (.app (.var 0) (.var 0)) (fold (k+1) (h+1)) ∧
    Typable 0 (.app (fold (k+1) (h+1)) (fold (k+1) (h+1))) ∧
    (∀ j, Descent.Follow 0 j (.app (.var 0) (fold (k+1) h)) → j+2 ≤ 2*h+4) ∧
    ¬ Typable (2*h+4) (.app dup (fold (k+1) (h+1))) := by
  refine ⟨silent (by omega) _ _ _,square _ _ _,fun _ s => ?_,?_⟩
  · have := oldCost s
    omega
  · rw [exact]
    omega

end FrontierResearch.DomainChain
