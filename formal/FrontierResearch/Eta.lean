import FrontierResearch.Spine

namespace FrontierResearch
open Ty Term

/-- Expand f on k fresh arguments in order. -/
def expand : Nat → Term → Term
  | 0, f => f
  | k+1, f => .lam (expand k (.app f.shift (.var 0)))

def eta (k : Nat) : Term := .lam (expand k (.var 0))

theorem Feed.ren (s : Feed i p t) (ρ : Nat → Nat) : Feed (ρ i) p (t.ren ρ) := by
  induction s with
  | start => exact .start
  | push _ h => exact .push h

theorem expandedCall (s : Feed i p t) (k : Nat) : ReturnCall i (p+k) k (expand k t) := by
  induction k generalizing i t p with
  | zero => exact .done s
  | succ k h =>
    rw [show p+(k+1) = p+1+k by omega]
    exact .later (h (.push (s.ren Nat.succ)))

theorem etaLower (s : SelfCall 0 m) (h : Typable n (.app (.lam m) (eta k))) : k+2 ≤ n := by
  have z : ReturnCall 0 k k (expand k (.var 0)) := by
    simpa using expandedCall (i := 0) .start k
  apply Nat.lt_of_not_ge
  intro le
  exact callBarrier s z (monotone le h)

namespace Eta

def ground := Ty.atom 2

def chain : Nat → Ty → Ty
  | 0, c => c
  | k+1, c => .arr ground (chain k c)

theorem closedChain (k : Nat) (h : Closed c) : Closed (chain k c) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ⟨True.intro,ih⟩

theorem expandChain (d : Deriv n Γ f (chain k c)) (h : Clean (.scope 0) Γ) :
    Deriv n Γ (expand k f) (chain k c) := by
  induction k generalizing Γ f with
  | zero => exact d
  | succ k l =>
    have e : Deriv n (ground :: Γ) (.app f.shift (.var 0)) (chain k c) :=
      .app (a := ground) (d.shift h) (.var rfl)
    have a : Closed ground := True.intro
    exact .lam a (l e (by simp [Clean,a]; exact h))

def stem (k : Nat) (a c : Ty) := Ty.arr a (chain k c)
def scheme (k : Nat) := Ty.all (.all (twice (stem k (.ref 1) (.ref 0))))

theorem closeChain (k : Nat) (ne : x ≠ 2) :
    (chain k c).close x d = chain k (c.close x d) := by
  induction k with
  | zero => rfl
  | succ k h => simp only [chain,ground,close,ne,if_false,h]

theorem typed (k n : Nat) : Deriv n [] (eta (k+1)) (scheme k) := by
  let X := stem k (.atom 0) (.atom 1)
  have cl : Closed X := ⟨True.intro,closedChain _ (c := .atom 1) True.intro⟩
  have g : Clean (.scope 0) [.atom 0,X] := by simp [Clean,cl,Ty.ok,Guard.atomOK]
  have d : Deriv n [.atom 0,X] (.app (.var 1) (.var 0)) (chain k (.atom 1)) :=
    .app (a := .atom 0) (.var rfl) (.var rfl)
  have e : Deriv n [] (eta (k+1)) (twice X) :=
    .lam cl (.lam (a := .atom 0) True.intro (expandChain d g))
  have v := Deriv.gen (x := 0) (by simp [Clean]) (Deriv.gen (x := 1) (by simp [Clean]) e)
  simpa [X,twice,stem,scheme,close,closeChain] using v

theorem openChain (k : Nat) :
    openAt u d (chain k c) = chain k (openAt u d c) := by
  induction k with
  | zero => rfl
  | succ k h => simp only [chain,ground,openAt,h]

theorem forkBound (i j : Nat) : forkCost i j ≤ max i j + 1 := by
  unfold forkCost
  split <;> omega

theorem levelChain (k : Nat) (le : c.level d ≤ 1) : (chain k c).level d ≤ k+1 := by
  induction k with
  | zero => exact le
  | succ k ih =>
    simp only [chain,ground,level]
    exact Nat.le_trans (forkBound _ _) (Nat.succ_le_succ (Nat.max_le.mpr ⟨Nat.zero_le _,ih⟩))

theorem levelStem (k : Nat) (l : a.level d ≤ 1) :
    (twice (stem k a (.ref 0))).level d ≤ k+3 := by
  have v := levelChain (c := .ref 0) k (d := d) (by simp [level]; split <;> decide)
  simp only [twice,stem,level,forkCost]
  split <;> split <;> omega

theorem useScheme (h : Deriv (k+3) Γ t (scheme k)) (p : Closed a) (q : Closed c) :
    Deriv (k+3) Γ t (twice (stem k a c)) := by
  have cost : (Ty.all (twice (stem k (.ref 1) (.ref 0)))).level 0 ≤ k+3 :=
    levelStem k (d := 1) (by decide)
  have v : Deriv (k+3) Γ t (.all (twice (stem k a (.ref 0)))) := by
    simpa [scheme,twice,stem,openAt,openChain] using Deriv.inst h cost p
  have lock := unchanged p (u := c)
  have w := Deriv.inst v (levelStem k (by omega : a.level 0 ≤ 1)) q
  simpa [twice,stem,openAt,openChain,lock.1] using w

theorem extra (k : Nat) : chain k (twice ground) = chain (k+1) ground := by
  induction k with
  | zero => rfl
  | succ k h => exact congrArg (Ty.arr ground) h

theorem etaUpper (k : Nat) : Typable (k+3) (.app dup (eta (k+1))) := by
  let X := chain (k+1) ground
  have c : Closed ground := True.intro
  have a : Closed X := closedChain _ c
  have t := typed (k := k) (k+3)
  have v : Deriv (k+3) [scheme k] (.var 0) (scheme k) := .var rfl
  have r : Deriv (k+3) [scheme k] (.var 0) (twice X) := useScheme v c c
  have l : Deriv (k+3) [scheme k] (.var 0) (twice (twice X)) := by
    have q := useScheme v a (c := twice ground) ⟨c,c⟩
    rw [stem,extra] at q
    exact q
  have h := t.closed (by simp [Clean])
  exact ⟨_,_,by simp [Clean],.app (.lam h (.app (a := twice X) (b := twice X) l r)) t⟩

end Eta

theorem etaExact (k n : Nat) : Typable n (.app dup (eta k)) ↔ k+2 ≤ n := by
  refine ⟨etaLower .here,fun le => ?_⟩
  cases k with
  | zero => exact (projectionOrder 0 n).mpr le
  | succ k => exact monotone le (Eta.etaUpper k)

end FrontierResearch
