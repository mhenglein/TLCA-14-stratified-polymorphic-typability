import FrontierResearch.HiddenRoot

namespace FrontierResearch.Hide
open Term Switch

/-- The only work in the operator before the final eraser is a
chain of calls. None has a lambda at its head until the last state. -/
inductive LeftRun : Nat → Term → Prop where
  | done : LeftRun 0 (.lam ident)
  | next : arity f = 0 → UniqueStep f g → LeftRun k g → LeftRun (k+1) f

theorem pushTrail (k : Nat) (z : arity f = 0) (s : UniqueStep f g) :
    UniqueStep (trail k f) (trail k g) := by
  induction k generalizing f g with
  | zero => exact s
  | succ _ ih => exact ih rfl (Column.push z s (.lam .var))

theorem leftTail (k : Nat) :
    LeftRun (k+1) (.app (trail k ((delay 0 k).subst (single dummy))) ident) := by
  have dv : Final dummy := .lam (.lam (.lam .var))
  have iv : Final ident := .lam .var
  induction k with
  | zero => exact .next rfl (onlyBeta (.lam iv) iv).unique .done
  | succ k ih =>
    rw [Column.delayEq,trail]
    have s := onlyBeta
      ((Column.tailFinal 0 k (σ := single dummy) dv).renamed Nat.succ) iv
    rw [← show ((delay 0 k).subst (single dummy)).shift =
      ((delay 0 k).subst (single dummy)).ren Nat.succ from rfl,eraseArgument] at s
    exact .next rfl (Column.push (flatTrail k rfl) (pushTrail k rfl s.unique) iv) ih

theorem leftRun (k : Nat) : LeftRun (k+2) (activeArm k) := by
  have d := onlyBeta (delayFinal 0 k) (show Final dummy from .lam (.lam (.lam .var)))
  exact .next rfl (Column.push (flatTrail k rfl) (pushTrail k rfl d.unique) (.lam .var))
    (leftTail k)

theorem rightRun (k : Nat) (t : Term) :
    ∃ u, Chain 1 (.app (first k) (payload t)) u := by
  have f := (payloadForm t).2.1
  exact ⟨_,.next (onlyBeta (delayFinal 0 k) f).unique
    (.stop (Column.tailFinal 0 k (σ := single (payload t)) f))⟩

theorem LeftRun.finish (h : LeftRun k f) (r : Term) : Steps (k+1) (.app f r) ident := by
  induction h with
  | done => exact .cons .root .nil
  | next _ s _ ih =>
    obtain ⟨_,b,_⟩ := s
    exact .cons (.fn b) ih

/-- No strategy assumption. An intermediate step can finish an
argument that the final beta step would have discarded. -/
theorem interleave (l : LeftRun k f) (r : Chain q a b) (s : Steps j (.app f a) t) :
    j ≤ k+q+1 ∧ (Final t → t = ident ∧ k+1 ≤ j) := by
  induction j generalizing f a k q with
  | zero =>
    cases s
    refine ⟨Nat.zero_le _,fun z => ?_⟩
    have w := l.finish a
    cases w with | cons m _ => exact (z m).elim
  | succ j ih =>
    cases s with
    | cons m s =>
      cases m with
      | root =>
        cases l with
        | next z => simp [arity] at z
        | done =>
          cases s with
          | nil => exact ⟨by omega,fun _ => ⟨rfl,by omega⟩⟩
          | cons e _ => exact ((show Final ident from .lam .var) e).elim
      | fn m =>
        cases l with
        | done => exact ((show Final (.lam ident) from .lam (.lam .var)) m).elim
        | next _ step l =>
          obtain ⟨_,_,u⟩ := step
          obtain ⟨_,rfl⟩ := u m
          obtain ⟨le,z⟩ := ih l r s
          exact ⟨by omega,fun g => ⟨(z g).1,Nat.succ_le_succ (z g).2⟩⟩
      | arg m =>
        cases r with
        | stop u => exact (u m).elim
        | next step r =>
          obtain ⟨_,_,u⟩ := step
          obtain ⟨_,rfl⟩ := u m
          obtain ⟨le,z⟩ := ih l r s
          exact ⟨by omega,fun g => ⟨(z g).1,Nat.le_succ_of_le (z g).2⟩⟩

theorem limits (s : Steps j (hide k t) u) :
    j ≤ k+5 ∧ (Final u → u = ident ∧ (j = k+4 ∨ j = k+5)) := by
  cases s with
  | nil => exact ⟨Nat.zero_le _,fun z => (z (oneRedex k t).1).elim⟩
  | cons b s =>
    obtain ⟨_,rfl⟩ := (oneRedex k t).2 b
    obtain ⟨_,r⟩ := rightRun k t
    obtain ⟨le,z⟩ := interleave (leftRun k) r s
    exact ⟨by omega,fun f => ⟨(z f).1,by have := (z f).2; omega⟩⟩

theorem lengths (k : Nat) (t : Term) :
    Steps (k+4) (hide k t) ident ∧ Steps (k+5) (hide k t) ident := by
  obtain ⟨_,r⟩ := rightRun k t
  cases r with
  | next s _ =>
    obtain ⟨_,b,_⟩ := s
    exact ⟨.cons (oneRedex k t).1 ((leftRun k).finish _),
      .cons (oneRedex k t).1 (.cons (.arg b) ((leftRun k).finish _))⟩

theorem terminates (k : Nat) (t : Term) : ¬ Diverges (hide k t) := by
  rintro ⟨f,e,q⟩
  have path : ∀ j i, Steps j (f i) (f (i+j)) := by
    intro j
    induction j with
    | zero => exact fun _ => .nil
    | succ j ih =>
      intro i
      obtain ⟨_,a⟩ := q i
      rw [show i+(j+1) = i+1+j by omega]
      exact .cons a (ih _)
  have run := path (k+6) 0
  rw [e] at run
  have := (limits run).1
  omega

end FrontierResearch.Hide
