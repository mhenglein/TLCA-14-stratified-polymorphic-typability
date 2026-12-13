import FrontierResearch.TransferBoundTail

namespace FrontierResearch.TransferBound
open Ty Term Prefix Hide Relay Switch Redirect

theorem deliver (j k e : Nat) (y : Term) :
    Run (.app (add y (.app (trail j (Used.ignore j (supply k e))) dup) k) dup)
      (Used.ignore e (.app dup dup)) := by
  have a := Beta.root (b := Used.ignore k (.lam (Used.ignore e (.app (.var 1) (.var 0))))) (u := dup)
  rw [Used.ignoreSub,subst,Used.ignoreSub,subst] at a
  have b : Run (.app (trail j (Used.ignore j (supply k e))) dup)
      (Used.ignore k (.lam (Used.ignore e (.app dup (.var 0))))) :=
    (feedRun j _).fn.trans (.one a)
  have g := (addRun b y k).trans (Used.ignored k _ y)
  have z := Beta.root (b := Used.ignore e (.app dup (.var 0))) (u := dup)
  rw [Used.ignoreSub,subst] at z
  exact g.fn.trans (.one z)

theorem visible (pos : 1 ≤ n) (h : Typable n (Used.ignore j t)) : Typable n t := by
  induction j with
  | zero => exact h
  | succ _ ih => exact ih (discardBody pos h)

/-- No amount of extra syntax on the result path saves another
hole. The two calls use different instances for the last domain. -/
theorem tooFew (le : k+3 ≤ n) (j m : Nat) : ¬ Safe n j k m := by
  let S := Used.ignore j (supply k m)
  let call := trail j (.var 0)
  let src := Term.app call dup
  let t := Term.app (.app (.var 1) src) (.app (trail k (.app call ident)) dup)
  let u := Term.app (.app (.var 2) src) (.app (fill 1 src k) dup)
  have cs : Scoped 0 S := ignoreScope _ (scope k m)
  have shifted : t.ren (liftIndex Nat.succ) =
      .app (.app (.var 2) src) (.app (trail k (.app call ident)) dup) := by
    unfold t src call
    simp only [ren,trailRen]
    rfl
  refine reject (t := t) (u := u) (v := src) (r := k) (by omega) (Nat.le_refl _) ?_ cs ?_ ?_ ?_ ?_
  · unfold S
    rw [ignoreArity,length]; omega
  · rw [shifted]
    have a := Source.here (ρ := id) (y := 1) (extra j dup)
    rw [renId] at a
    exact .fn (.arg a)
  · rw [shifted]
    exact .arg (.fn (.here (withTrail (extra j ident) k)))
  · have c : Closed bottom := Nat.zero_lt_one
    have s : Deriv n [] S (pad j (scheme k m)) := padTerm (supplier _ _ _) _
    have g : Deriv n [pad j (scheme k m),bottom] call (scheme k m) :=
      Used.along j (.var rfl)
    have short : Deriv n [] dup (.arr bottom B) :=
      .lam c (.app (fromLeaf (.var rfl) (by omega) ⟨c,closedB⟩) (.var rfl))
    have left := Deriv.app (openRoute le g c) (weakenClosed short)
    have idB : Deriv n [] ident (.arr B B) := .lam closedB (.var rfl)
    have right := Used.along k (.app (openRoute le g closedB) (weakenClosed idB))
    exact join (by omega) s left (.app right (weakenClosed (db (by omega))))
  · intro d
    have b := (d.step .root).argument
    change Typable n (.app ((fill 1 src k).subst (single S)) dup) at b
    rw [fillSub,show src = .app (trail j (.var 0)) dup from rfl,subst,trailSub] at b
    obtain ⟨_,r⟩ := deliver j k m (.var 0)
    exact noLoop n (visible (by omega) (b.steps r))

/-- Exact universal guard on the syntax of a transfer. With r=j+1
inputs and n≥2, at least n−2 holes and r+n−1 lambdas are necessary
and sufficient, independently of one another. -/
theorem exactGuard (pos : 2 ≤ n) (j k m : Nat) :
    Safe n j k m ↔ n ≤ k+2 ∧ j+n ≤ m := by
  refine ⟨fun h => ⟨?_,?_⟩,fun ⟨a,b⟩ => enough pos a b⟩
  · exact Nat.le_of_not_gt (fun bad => tooFew bad j m h)
  · apply Nat.le_of_not_gt
    intro bad
    have r := tooShort (m := m) j (n-2) k (by omega)
    rw [Nat.sub_add_cancel pos] at r
    exact r h

theorem edges :
    Safe 2 0 0 2 ∧ Safe 2 0 9 2 ∧ ¬ Safe 2 0 9 1 ∧ ¬ Safe 3 0 0 12 := by
  exact ⟨enough (by decide) (by decide) (by decide),
    enough (by decide) (by decide) (by decide), tooShort 0 0 9 (by decide),
    tooFew (by decide) 0 12⟩

end FrontierResearch.TransferBound
