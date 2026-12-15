import FrontierResearch.CopiesBuild
import FrontierResearch.CopiesChain

namespace FrontierResearch.Copies
open Ty Term Overlay

def arrows : Nat → Ty → Ty
  | 0, a => a
  | r+1, a => .arr bottom (arrows r a)

def shortType (k : Nat) := Ty.all (arrows k (.ref 0))
def longType (k : Nat) := arrows (k+1) bottom
def changeType (k : Nat) := Ty.arr (shortType k) (longType k)

theorem arrowsScope (r : Nat) (c : a.ok (.scope d)) : (arrows r a).ok (.scope d) := by
  induction r with
  | zero => exact c
  | succ _ ih => exact ⟨weaken clBottom (Nat.zero_le _),ih⟩

theorem shortClosed (k : Nat) : Closed (shortType k) :=
  arrowsScope k (a := .ref 0) (d := 1) Nat.zero_lt_one

theorem longClosed (k : Nat) : Closed (longType k) := arrowsScope _ clBottom

theorem arrowsLevel (r : Nat) : (arrows r (.ref 0)).level 0 = r+1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [arrows,level,ih,show bottom.level 0 = 0 from rfl]
    simp [forkCost]

theorem arrowsOpen (r : Nat) (a : Ty) : openAt a 0 (arrows r (.ref 0)) = arrows r a := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [arrows,openAt,ih,noHit bottom 0 rfl]
    rfl

theorem arrowsClose (r x : Nat) : (arrows r (.atom x)).close x 0 = arrows r (.ref 0) := by
  induction r with
  | zero => simp [arrows,Ty.close]
  | succ r ih =>
    have h : bottom.ok (.fresh x) := True.intro
    rw [arrows,Ty.close,ih,noClose h]
    rfl

theorem shortAt (h : Deriv (k+1) Γ t (shortType k)) (c : Closed a) :
    Deriv (k+1) Γ t (arrows k a) := by
  rw [← arrowsOpen]
  exact .inst h (Nat.le_of_eq (arrowsLevel k)) c

theorem extendShort (h : Deriv (k+1) Γ t (shortType k)) : Deriv (k+1) Γ t (longType k) := by
  have e (k : Nat) : arrows k (.arr bottom bottom) = longType k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (Ty.arr bottom) ih
  rw [← e]
  exact shortAt h ⟨clBottom,clBottom⟩

theorem identityChange (k : Nat) (Γ) : Deriv (k+1) Γ ident (changeType k) :=
  .lam (shortClosed k) (extendShort (.var rfl))

theorem dummyAt (r : Nat) (o : Nat) (h : Γ[o]? = some bottom) (c : Closed a) :
    Deriv (k+1) Γ (dummy r o) (arrows r a) := by
  induction r generalizing Γ o with
  | zero => exact fromLeaf (.var h) (by omega) c
  | succ r ih =>
    have e : dummy (r+1) o = .lam (dummy r (o+1)) := by
      simp only [dummy,wrap,show o+(r+1) = o+1+r by omega]
    rw [e]
    exact .lam clBottom (ih (o+1) (by exact h))

theorem dummyShort (k : Nat) (h : Γ[o]? = some bottom) :
    Deriv (k+1) Γ (dummy k o) (shortType k) := by
  obtain ⟨x,f⟩ := pickFresh Γ
  have v := Deriv.gen f (dummyAt (k := k) k o h (a := .atom x) True.intro)
  rw [arrowsClose] at v
  exact v

theorem dummyLong (k : Nat) (h : Γ[o]? = some bottom) :
    Deriv (k+1) Γ (dummy k o) (longType k) := extendShort (dummyShort k h)

end FrontierResearch.Copies
