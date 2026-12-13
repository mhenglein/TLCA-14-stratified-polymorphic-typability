import FrontierResearch.BatchExact
import FrontierResearch.Joint
import FrontierResearch.Hidden

namespace FrontierResearch.Batch
open Msg Reply Ty

/-- The first reader's test. The redirect carries token 1. The original
seal binds key 0, which is precisely the key being replayed. -/
def shadow (k : Nat) : Board :=
  [post 0 (hideKey 0 1), post 1 (token 0), post 2 (token 1),
   replay 0 0 2 3, post 3 (hideKey 0 4), post 4 (token k)]

theorem shadowIff : Runs (shadow k) ↔ k = 0 := by
  rw [exactBoard]
  constructor
  · rintro ⟨v,_,h⟩
    simp only [shadow,validCons,Holds,read] at h
    obtain ⟨a,b,c,e,g,l,_⟩ := h
    rw [a,b,c,g,l] at e
    by_cases t : k = 0
    · exact t
    simp [replace,sub,close,Ne.symm t] at e
  · rintro rfl
    let v : Val := fun x => if x = 0 ∨ x = 3 then .all (.ref 0)
      else if x = 2 then .atom 1 else .atom 0
    refine ⟨v,?_,?_⟩
    · intro x
      unfold v
      split
      · exact Nat.zero_lt_one
      split <;> exact True.intro
    · simp [shadow,Holds,read,v,replace,sub,close,Valid]

/-- Replaying key 0 to 1 under an unrelated seal cannot capture it.
Here both results have the same apparent constructor tree. -/
def capture (key : Nat) : Board :=
  [post 0 (hideKey 2 1), post 1 (token 0), post 2 (token 1),
   replay 0 0 2 3, post 3 (hideKey key 2)]

theorem noCapture : ¬Runs (capture 1) := by
  intro h
  obtain ⟨v,_,d⟩ := h.sound
  simp only [capture,validCons,Holds,read] at d
  obtain ⟨a,b,c,e,g,_⟩ := d
  rw [a,b,c,g,c] at e
  simp [replace,sub,close,put] at e

theorem safeCapture : Runs (capture 2) := by
  let v : Val := fun x => match x with
    | 0 => .all (.atom 0)
    | 1 => .atom 0
    | 2 => .atom 1
    | _ => .all (.atom 1)
  apply complete (v := v)
  · intro x
    match x with
    | 0 | 1 | 2 | _+3 => exact True.intro
  · simp [capture,Holds,read,v,replace,sub,close,put,Valid]

theorem badInspection (h : Runs s) (m : probe i d x ∈ s) (l : Leak s i d x) : False := by
  obtain ⟨v,_,p⟩ := h.sound
  exact Nat.not_lt.mpr (show depth i (v x) ≤ d from p _ m) (p.leak l)

theorem nestedKey :
    ¬ Runs [post 0 (hideKey 1 1), post 1 (Reply.call 2 3),
      post 3 (hideKey 2 4), post 4 (token 0), probe 0 1 0] := by
  intro h
  apply badInspection (i := 0) (d := 1) (x := 0) h (by simp)
  exact .inside (k := 1) (a := 1) (by simp) (by decide)
    (.output (a := 2) (b := 3) (by simp)
      (.inside (k := 2) (a := 4) (by simp) (by decide) (.hit (by simp))))

theorem returnLoop : ¬Runs [post 0 (Reply.call 1 0)] := by
  intro h
  obtain ⟨v,_,p⟩ := h.sound
  have e : v 0 = .arr (v 1) (v 0) := p _ List.mem_cons_self
  have u := congrArg weight e
  rw [weight] at u
  have := positive (v 0)
  omega

theorem lateUse : Runs [replay 0 0 2 1,post 2 (Reply.call 3 4)] := by
  let v : Val := fun x => if x = 2 then .arr (.atom 1) (.atom 1) else .atom 1
  apply complete (v := v)
  · intro x
    unfold v
    split
    · exact ⟨True.intro,True.intro⟩
    · exact True.intro
  · simp [Holds,read,v,replace,sub,put,Valid]

theorem overlapping :
    connect 0 1 2 0 0 = connect 0 1 2 0 1 ∧
    connect 0 0 1 2 1 = connect 0 0 1 2 2 := by decide

/-- Source controls use earlier thresholds, separately from the board tests. -/
theorem ordinary (n : Nat) : Accept n (.app ident ident) :=
  acceptOfTyping (redex n)

theorem sharedFirst (k n : Nat) : Accept n (.app dup (first k)) ↔ k+2 ≤ n :=
  (exactRun _ _).trans (projectionOrder k n)

theorem mixedFour (k n : Nat) :
    Accept n (Switch.test k dup ident (Uniform.constant k)) ↔ k+2 ≤ n :=
  (exactRun _ _).trans (Uniform.jointCost k n)

theorem dormant (k n : Nat) :
    (Accept n (Hidden.program k (first k)) ↔ k+2 ≤ n) ∧
    (Accept n (Hidden.program k (Hidden.last k)) ↔ 2 ≤ n) :=
  ⟨(exactRun _ _).trans (Hidden.hard k n),(exactRun _ _).trans (Hidden.easy k n)⟩

theorem openDiscard (pos : 2 ≤ n) :
    Accept n (.app (Term.var 0).discard (.app dup ident)) ∧
    ¬Accept n (.app (Term.var 0).discard (.app dup (first (n-1)))) := by
  have v : Typable n (.var 0) := ⟨[.atom 0],_,by simp [Clean,ok,Guard.atomOK],.var rfl⟩
  have h : 1 ≤ n := by omega
  rw [exactRun,exactRun,erasing h,erasing h,projectionOrder]
  exact ⟨⟨v,monotone pos orderTwo⟩,fun a => by omega⟩

end FrontierResearch.Batch
