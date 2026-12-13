import FrontierResearch.ContactExact
import FrontierResearch.BatchOmega

namespace FrontierResearch.Contact
open Ty Fixed Msg Reply

/-- A call binds its own names. Even a replay on the identical name
must not intercept that occurrence bound by the call. -/
def shadow (key : Nat) : Board :=
  [post 0 (Reply.call [0,3] 1 1), post 1 (token 0), post 2 (token 1),
   replay [0] 0 (fun _ => 2) 3, post 3 (Reply.call [0,3] 4 4), post 4 (token key)]

theorem shadowGood : Runs 2 (shadow 0) := by
  let v : Val := fun i => if i = 0 ∨ i = 3 then .all (.arr (.ref 0) (.ref 0))
    else if i = 2 then .atom 1 else .atom 0
  apply complete (v := v) (by decide)
  · intro i
    unfold v
    split
    · exact ⟨⟨Nat.zero_lt_one,Nat.zero_lt_one⟩,⟨by decide,by decide⟩,True.intro,True.intro⟩
    split <;> exact ⟨True.intro,True.intro⟩
  · simp [shadow,Strong,Good,Holds,read,Size,Away,v,Function.comp_def]
    decide

theorem shadowBad : ¬Runs 2 (shadow 1) := by
  intro h
  obtain ⟨v,_,p⟩ := h.sound (by decide)
  simp only [shadow,validCons,Holds,read] at p
  obtain ⟨a,b,c,e,g,l,_⟩ := p
  simp only [a,b,c,g,l,Function.comp_def] at e
  contradiction

/-- Replay on 0 redirects to token 1. Key 1 must remain free. -/
def capture (key : Nat) : Board :=
  [post 0 (Reply.call [2,3] 1 1), post 1 (token 0), post 2 (token 1),
    replay [0] 0 (fun _ => 2) 3, post 3 (Reply.call [key,3] 2 2)]

theorem captureBad : ¬Runs 2 (capture 1) := by
  intro h
  obtain ⟨v,_,p⟩ := h.sound (by decide)
  simp only [capture,validCons,Holds,read] at p
  obtain ⟨a,b,c,e,g,_⟩ := p
  simp only [a,b,c,g,Function.comp_def] at e
  contradiction

theorem captureGood : Runs 2 (capture 2) := by
  let v : Val := fun i => match i with
    | 0 => .arr (.atom 0) (.atom 0)
    | 1 => .atom 0
    | 2 => .atom 1
    | _ => .arr (.atom 1) (.atom 1)
  apply complete (v := v) (by decide)
  · intro i
    match i with
    | 0 | _+3 => exact ⟨⟨True.intro,True.intro⟩,True.intro,True.intro⟩
    | 1 | 2 => exact ⟨True.intro,True.intro⟩
  · simp [capture,Strong,Good,Holds,read,Size,Away,v,Function.comp_def]
    decide

theorem safeRun (h : Runs n s) : Safe s := by
  obtain ⟨d,h⟩ := h
  cases d with
  | zero => exact (show Quiet s from h).toSafe
  | succ => exact h.1

theorem returnLoop (n : Nat) (ks : List Nat) : ¬Runs n [post 0 (Reply.call ks 1 0)] := by
  intro h
  have a := (safeRun h).stops 0
  have e : Next [post 0 (Reply.call ks 1 0)] 0 0 := .right List.mem_cons_self
  suffices ∀ x, Acc (Next [post 0 (Reply.call ks 1 0)]) x →
      ¬Next [post 0 (Reply.call ks 1 0)] x x from this 0 a e
  intro x ax
  induction ax with
  | intro _ _ ih => exact fun r => ih _ r r

theorem exposed (n : Nat) : ¬Runs n [post 0 (Reply.call [1,2] 1 2),post 2 (token 0),probe 0 1 0] := by
  intro h
  exact (safeRun h).probes (i := 0) (d := 1) (x := 0) (by simp)
    (.right (ks := [1,2]) (a := 1) (b := 2) (by simp) (by decide) (.hit (by simp)))

/-- Program regressions reuse independent order calculations. -/
theorem ordinary (pos : 1 ≤ n) : Wins n (.app ident ident) := strategy pos (redex _)

theorem sharedFirst (pos : 1 ≤ n) (k : Nat) :
    May n (.app dup (first k)) ↔ k+2 ≤ n :=
  (traceExact pos _).trans (projectionOrder k n)

theorem mixedFour (pos : 1 ≤ n) (k : Nat) :
    Wins n (Switch.test k dup ident (Uniform.constant k)) ↔ k+2 ≤ n :=
  (gameExact pos _).trans (Uniform.jointCost k n)

theorem dormant (pos : 1 ≤ n) (k : Nat) :
    (May n (Hidden.program k (first k)) ↔ k+2 ≤ n) ∧
    (May n (Hidden.program k (Hidden.last k)) ↔ 2 ≤ n) :=
  ⟨(traceExact pos _).trans (Hidden.hard k n),(traceExact pos _).trans (Hidden.easy k n)⟩

theorem erased (pos : 1 ≤ n) : ¬May n (.app ident.discard (.app dup dup)) :=
  fun h => Batch.Omega.cannotType n (h.sound pos).argument

end FrontierResearch.Contact
