import FrontierResearch.TransferBoundMask

namespace FrontierResearch.TransferBound
open Term Ty Hide Redirect Prefix Switch Relay

theorem plus (u v : Term) (h k : Nat) : add u v (h+k) = add u (add u v h) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,add,ih,add]

theorem trailPlus (u : Term) (h k : Nat) :
    trail (h+k) u = trail k (trail h u) := by
  induction h generalizing u with
  | zero => rw [Nat.zero_add]; rfl
  | succ h ih => rw [Nat.succ_add,trail,trail,ih]

theorem useI (pos : 2 ≤ n) (h : Deriv n Γ t polyId) :
    Deriv n Γ (.app t ident) polyId :=
  .app (.inst (b := .arr (.ref 0) (.ref 0)) (u := polyId)
    h pos ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩) (weakenClosed (identityType _))

theorem repeatI (pos : 2 ≤ n) (k : Nat) (h : Deriv n Γ t polyId) :
    Deriv n Γ (trail k t) polyId := by
  induction k generalizing t with
  | zero => exact h
  | succ _ ih => exact ih (useI pos h)

/-- The projection consumes h holes. The copied term consumes k more,
then the pending I, and returns D to the surrounding D. -/
theorem tooShort (j h k : Nat) (l : m ≤ j+1+h) : ¬ Safe (h+2) j k m := by
  let Q := Used.ignore k dup.discard
  let S := Used.ignore j (first h)
  let call := trail j (.var 0)
  let src := Term.app call Q
  let t := Term.app (.app (.var 1) src) (.app dup (.app (trail (h+k) (.app call ident)) ident))
  let u := Term.app (.app (.var 2) src) (.app dup (.app (fill 1 src (h+k)) ident))
  have cq : Scoped 0 Q := ignoreScope _ ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
  have cs : Scoped 0 S := ignoreScope _ (Silent.firstScoped h)
  have shifted : t.ren (liftIndex Nat.succ) = .app (.app (.var 2) src)
      (.app dup (.app (trail (h+k) (.app call ident)) ident)) := by
    unfold t src call
    simp only [ren,trailRen,cq.keepRen (by simp)]
    rfl
  refine reject (t := t) (u := u) (v := src) (r := h+k) (by omega) (by omega) ?_ cs ?_ ?_ ?_ ?_
  · rw [show arity S = j+(h+1) from (ignoreArity _ _).trans (by rw [arityFirst])]
    omega
  · rw [shifted]
    have e := Source.here (ρ := id) (y := 1) (extra j Q)
    rw [renId] at e
    exact .fn (.arg e)
  · rw [shifted]
    exact .arg (.arg (.fn (.here (withTrail (extra j ident) (h+k)))))
  · have pos : 2 ≤ h+2 := by omega
    have s : Deriv (h+2) [] S (pad j (selector h)) := padTerm (projectionType _ _) _
    have g : Deriv (h+2) [pad j (selector h),bottom] call (selector h) :=
      Used.along j (.var rfl)
    have q : Deriv (h+2) [] Q (pad k (.arr polyId (.arr polyId polyId))) :=
      padTerm (Computed.wrapType (db pos)) _
    have a := Deriv.app (startCall g (Nat.le_refl _) (q.closed (by simp [Clean]))) (weakenClosed q)
    have c : Closed polyId := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
    have b := trailType pos h c (.app (startCall g (Nat.le_refl _) c) (weakenClosed (identityType _)))
    unfold t
    rw [trailPlus]
    exact join (by omega) s a (.app (weakenClosed (db pos)) (useI pos (repeatI pos k b)))
  · intro d
    have b := (d.step .root).argument
    change Typable (h+2) (.app dup (.app ((fill 1 src (h+k)).subst (single S)) ident)) at b
    rw [fillSub,show src = .app (trail j (.var 0)) Q from rfl,subst,trailSub,
        cq.keepSub (by simp),plus] at b
    have f := (addRun ((feedRun j (first h)).fn (v := Q)) (.var 0) h).trans
      (arrive h Q (.var 0))
    have g := (addRun f (.var 0) k).trans (Used.ignored k dup.discard (.var 0))
    obtain ⟨_,r⟩ := (g.fn (v := ident)).arg (v := dup)
    exact noLoop _ ((b.steps r).step (.arg .root))

end FrontierResearch.TransferBound
