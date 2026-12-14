import FrontierResearch.DomainChainTrace
import FrontierResearch.RecallControls

namespace FrontierResearch.DomainChain
open Ty Term Hide

/-- Start with the (k+1)-ary first projection.
At each step put the previous term in argument position. -/
def fold (k : Nat) : Nat → Term
  | 0 => first k
  | h+1 => .lam (.app (.var 0) (fold k h))

def base (k : Nat) (a : Ty) := Ty.arr a (pad k a)

def result (k : Nat) := pad k (base k polyId)

def shape (k : Nat) (a : Ty) : Nat → Ty
  | 0 => base k a
  | h+1 => .arr (.arr (shape k a h) (result k)) (result k)

theorem resultOk (k : Nat) : Closed (result k) := by
  have p : Closed polyId := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  exact Computed.padOk k (a := base k polyId) ⟨p,Computed.padOk k p⟩

theorem padFresh (k : Nat) (c : a.ok (.fresh x)) : (pad k a).ok (.fresh x) := by
  induction k with
  | zero => exact c
  | succ k ih => exact ⟨⟨trivial,trivial⟩,ih⟩

theorem resultFresh (k x : Nat) : (result k).ok (.fresh x) := by
  have f : polyId.ok (.fresh x) := ⟨trivial,trivial⟩
  exact padFresh k (a := base k polyId) ⟨f,padFresh k f⟩

theorem inhabit (k h : Nat) (c : Closed a) : Deriv n [] (fold k h) (shape k a h) := by
  induction h with
  | zero => exact padFirst k c
  | succ h ih =>
    exact .lam (a := .arr (shape k a h) (result k))
      ⟨ih.closed (by simp [Clean]),resultOk k⟩ (.app (.var rfl) (weakenClosed ih))

/-- At every height the larger instance accepts the smaller one
and returns the same result. -/
theorem matchUp (k h : Nat) :
    shape k (base k polyId) h = .arr (shape k polyId h) (result k) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [shape,ih]; rfl

theorem square (n k h : Nat) : Typable n (.app (fold k h) (fold k h)) := by
  have p : Closed polyId := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  have f := inhabit (n := n) k h (a := base k polyId) ⟨p,Computed.padOk k p⟩
  rw [matchUp] at f
  exact ⟨[],_,by simp [Clean],.app f (inhabit k h p)⟩

theorem budget (k h : Nat) (a : Ty) :
    let b := (shape k (.atom 0) h).close 0 0
    openAt a 0 b = shape k a h ∧ b.level 0 = k+2+2*h := by
  induction h with
  | zero =>
    obtain ⟨p,l⟩ := Computed.padDepth k a
    simp [shape,base,Ty.close,openAt,level,p,l,forkCost]
  | succ h ih =>
    obtain ⟨p,l⟩ := unchanged (resultOk k) (u := a)
    simp only [shape,Ty.close,noClose (resultFresh k 0),openAt,p,level,l,ih.1,ih.2,forkCost]
    simp
    omega

def scheme (k h : Nat) := Ty.all ((shape k (.atom 0) h).close 0 0)

theorem instanceAt (le : k+2+2*h ≤ n) (c : Closed a) :
    Deriv n [scheme k h] (.var 0) (shape k a h) := by
  obtain ⟨e,v⟩ := budget k h a
  rw [← e]
  exact .inst (.var rfl) (by rw [v];exact le) c

theorem upper (le : k+2+2*h ≤ n) : Typable n (.app dup (fold k h)) := by
  have p : Closed polyId := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  have f := instanceAt le (a := base k polyId) ⟨p,Computed.padOk k p⟩
  rw [matchUp] at f
  have d : Deriv n [] (fold k h) (scheme k h) :=
    .gen (x := 0) (by simp [Clean]) (inhabit k h (a := .atom 0) trivial)
  have c : Clean (.scope 0) [] := by simp [Clean]
  exact ⟨[],_,c,.app (.lam (d.closed c) (.app f (instanceAt le p))) d⟩

end FrontierResearch.DomainChain
