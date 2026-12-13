import FrontierResearch.Return
import FrontierResearch.Low

namespace FrontierResearch
open Ty

/-- Ignore r inputs independently, then return b. Here b is locally closed. -/
def waitFor : Nat → Ty → Ty
  | 0, b => b
  | r+1, b => .all (.arr (.ref 0) (waitFor r b))

def selector (k : Nat) : Ty :=
  .all ((Ty.arr (.atom 0) (waitFor k (.atom 0))).close 0 0)

theorem waitClosed (r : Nat) (c : Closed b) : Closed (waitFor r b) := by
  induction r with
  | zero => exact c
  | succ r ih => exact ⟨Nat.zero_lt_one, weaken ih (Nat.zero_le 1)⟩

theorem selectorClosed (k : Nat) : Closed (selector k) :=
  scopeClose (a := .arr (.atom 0) (waitFor k (.atom 0))) (d := 0)
    ⟨True.intro, waitClosed _ (b := .atom 0) True.intro⟩

theorem waitFresh (r : Nat) (h : b.ok (.fresh x)) : (waitFor r b).ok (.fresh x) := by
  induction r with
  | zero => exact h
  | succ _ ih => exact ⟨True.intro,ih⟩

theorem delayType (k i : Nat) (e : Γ[i]? = some (.atom 0))
    (f : ∀ y, i < y → Clean (.fresh y) Γ) :
    Deriv n Γ (delay i k) (waitFor k (.atom 0)) := by
  induction k generalizing Γ i with
  | zero => exact .var e
  | succ k ih =>
    have d : Deriv n (.atom (i+1) :: Γ) (delay (i+1) k) (waitFor k (.atom 0)) := by
      apply ih (i+1) (by exact e)
      intro y lt v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Nat.ne_of_gt lt
      · exact f y (by omega) _ hv
    have q := Deriv.gen (f (i+1) (Nat.lt_succ_self _)) (Deriv.lam (a := .atom (i+1)) True.intro d)
    have z := waitFresh k (x := i+1) (b := .atom 0) (Nat.succ_ne_zero _)
    rw [close, noClose z] at q
    simpa only [close, if_true, delay, waitFor] using q

theorem projectionType (k n : Nat) : Deriv n [] (first k) (selector k) := by
  refine .gen (x := 0) (by simp [Clean]) (.lam (a := .atom 0) True.intro ?_)
  apply delayType k 0 rfl
  intro y ly b hb
  rcases List.mem_singleton.mp hb with rfl
  exact Nat.ne_of_gt ly

theorem waitSubst (k d : Nat) (u : Ty) :
    openAt u d ((waitFor k (.atom 0)).close 0 d) = waitFor k u ∧
    ((waitFor k (.atom 0)).close 0 d).level d = k+1 := by
  induction k generalizing d with
  | zero => simp [waitFor, close, openAt, level]
  | succ k ih =>
    obtain ⟨e,z⟩ := ih (d+1)
    simp [waitFor, close, level, openAt, e, z, forkCost]

theorem startCall (h : Deriv n Γ f (selector k)) (le : k+2 ≤ n) (c : Closed a) :
    Deriv n Γ f (.arr a (waitFor k a)) := by
  unfold selector at h
  have cost : ((Ty.arr (.atom 0) (waitFor k (.atom 0))).close 0 0).level 0 ≤ n := by
    rw [close, level, (waitSubst k 0 a).2]
    simp only [close, level, if_true, forkCost]
    split <;> omega
  have p := Deriv.inst h cost c
  simpa only [close, openAt, if_true, (waitSubst k 0 a).1] using p

theorem skipCall (h : Deriv n Γ f (waitFor (r+1) b)) (le : 2 ≤ n) (cb : Closed b)
    (c : Closed a) : Deriv n Γ f (.arr a (waitFor r b)) := by
  obtain ⟨e,z⟩ := unchanged (waitClosed r cb) (u := a)
  have cost : (Ty.arr (.ref 0) (waitFor r b)).level 0 ≤ n := by
    rw [level, z]; exact le
  simpa only [openAt, if_true, e] using Deriv.inst h cost c

theorem addWait (s r : Nat) : waitFor s (waitFor r b) = waitFor (s+r) b := by
  induction s with
  | zero => simp [waitFor]
  | succ _ ih => rw [Nat.succ_add, waitFor, waitFor, ih]

/-- Unannotated binary application trees. Each leaf refers to the same slot. -/
inductive Calls where
  | x
  | join (f a : Calls)

namespace Calls

def term : Calls → Term
  | .x => .var 0
  | .join f a => .app f.term a.term

def pending (k : Nat) : Calls → Nat
  | .x => 0
  | .join f a =>
    match pending k f with
    | 0 => k + pending k a
    | r+1 => r

theorem evaluate (t : Calls) (le : k+2 ≤ n) :
    Deriv n [selector k] t.term (waitFor (t.pending k) (selector k)) := by
  induction t with
  | x => exact .var rfl
  | join f a ih jh =>
    have ca := waitClosed (a.pending k) (selectorClosed k)
    rw [term, pending]
    cases p : f.pending k with
    | zero =>
      rw [p] at ih
      have d := Deriv.app (startCall ih le ca) jh
      rw [addWait] at d
      exact d
    | succ r =>
      rw [p] at ih
      exact .app (skipCall ih (by omega) (selectorClosed k) ca) jh

theorem self (f a : Calls) : SelfCall 0 (.app f.term a.term) := by
  cases f with
  | join l r => exact .left (self l r)
  | x =>
    cases a with
    | x => exact .here
    | join l r => exact .right (self l r)
termination_by sizeOf f + sizeOf a
decreasing_by all_goals simp_wf; omega

theorem exactOrder (f a : Calls) (k n : Nat) :
    Typable n (.app (.lam (f.join a).term) (first k)) ↔ k+2 ≤ n := by
  constructor
  · intro h
    by_cases le : n ≤ k+1
    · exact (projectionBarrier (self f a) le h).elim
    · omega
  · intro le
    exact ⟨[],_,by simp [Clean], .app (.lam (selectorClosed k) ((f.join a).evaluate le))
      (projectionType k n)⟩

end Calls

theorem projectionOrder (k n : Nat) :
    Typable n (.app dup (first k)) ↔ k+2 ≤ n :=
  Calls.exactOrder .x .x k n

theorem allStrict (n : Nat) :
    ∃ t, Typable (n+1) t ∧ ¬Typable n t := by
  cases n with
  | zero => exact ⟨_, strictOne⟩
  | succ k =>
    exact ⟨_, (projectionOrder k _).mpr (Nat.le_refl _),
      fun h => Nat.not_succ_le_self _ ((projectionOrder k _).mp h)⟩

end FrontierResearch
