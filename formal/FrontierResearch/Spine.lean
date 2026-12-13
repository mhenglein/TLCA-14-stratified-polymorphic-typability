import FrontierResearch.Active
import FrontierResearch.Blocks

namespace FrontierResearch.Ty

/-- The right spine ignores quantifiers. A substitution can lengthen it
only when it hits the final leaf. -/
def rightLen : Ty → Nat
  | .all a => rightLen a
  | .arr _ b => rightLen b + 1
  | _ => 0

def ends (x : Nat) : Ty → Prop
  | .atom y => x = y
  | .ref _ => False
  | .all a => ends x a
  | .arr _ b => ends x b

/-- The last leaf is a reference bound by one of the d local binders
or by a binder still to be crossed. -/
def internal (d : Nat) : Ty → Prop
  | .atom _ => False
  | .ref i => i < d
  | .all a => internal (d+1) a
  | .arr _ b => internal d b

theorem terminal (c : a.ok (.scope d)) : internal d a ∨ ∃ x, ends x a := by
  induction a generalizing d with
  | atom => exact .inr ⟨_,rfl⟩
  | ref => exact .inl c
  | all _ h => exact h c
  | arr _ _ _ h => exact h c.2

theorem ends.fresh (e : ends x a) (c : a.ok (.fresh y)) : x ≠ y := by
  induction a with
  | atom => simp [ends] at e; subst x; exact Ne.symm c
  | ref => contradiction
  | all _ h => exact h e c
  | arr _ _ _ h => exact h e c.2

theorem lenClose (a : Ty) : (a.close x d).rightLen = a.rightLen := by
  induction a generalizing d with
  | atom => simp only [close]; split <;> rfl
  | ref => rfl
  | all _ h => exact h
  | arr _ _ _ h => exact congrArg Nat.succ h

theorem ends.close (e : ends x a) (ne : x ≠ y) : ends x (a.close y d) := by
  induction a generalizing d with
  | atom => simp [ends] at e; subst x; simp [Ty.close,ends,Ne.symm ne]
  | ref => contradiction
  | all _ h => exact h e
  | arr _ _ _ h => exact h e

theorem internal.close (e : internal j a) : internal j (a.close y d) := by
  induction a generalizing d j with
  | atom => contradiction
  | ref => exact e
  | all _ h => exact h e
  | arr _ _ _ h => exact h e

theorem lenOpen (a : Ty) : a.rightLen ≤ (openAt u d a).rightLen := by
  induction a generalizing d with
  | atom | ref => exact Nat.zero_le _
  | all _ h => exact h
  | arr _ _ _ h => exact Nat.succ_le_succ h

theorem ends.opened (e : ends x a) :
    ends x (openAt u d a) ∧ (openAt u d a).rightLen = a.rightLen := by
  induction a generalizing d with
  | atom => exact ⟨e,rfl⟩
  | ref => contradiction
  | all _ h => exact h e
  | arr _ _ _ h => exact ⟨(h e).1,congrArg Nat.succ (h e).2⟩

theorem internal.opened (e : internal j a) (l : j ≤ d) :
    internal j (openAt u d a) ∧ (openAt u d a).rightLen = a.rightLen := by
  induction a generalizing d j with
  | atom => contradiction
  | ref i =>
    have ne := Nat.ne_of_gt (Nat.lt_of_lt_of_le (show i < j from e) l)
    rw [openAt,if_neg ne]
    exact ⟨e,rfl⟩
  | all _ h => exact h e (Nat.succ_le_succ l)
  | arr _ _ _ h => exact ⟨(h e l).1,congrArg Nat.succ (h e l).2⟩

theorem deepEnd (a : Ty) (l : a.level d ≤ a.rightLen) :
    (openAt u d a).rightLen = a.rightLen := by
  induction a generalizing d with
  | atom => rfl
  | ref i =>
    simp [level,rightLen] at l
    simp [openAt,l]
  | all _ h => exact h l
  | arr _ _ _ h =>
    apply congrArg Nat.succ
    apply h
    simp only [level,forkCost,rightLen] at l
    split at l <;> omega

/-- The first domain is long enough, or its last slot is internal.
The codomain is at least as long as this first domain. -/
def Frame (k : Nat) : Ty → Prop
  | .all b => Frame k b
  | .arr a b => (k ≤ a.rightLen ∨ internal 0 a) ∧ a.rightLen ≤ b.rightLen
  | _ => False

theorem Frame.close (h : Frame k a) :
    Frame k (a.close x d) ∧ (a.close x d).face.rightLen = a.face.rightLen := by
  induction a generalizing d with
  | atom | ref => contradiction
  | all _ p => exact p h
  | arr a b =>
    rw [Ty.close,Frame,face,face,lenClose,lenClose]
    exact ⟨⟨h.1.imp_right internal.close,h.2⟩,rfl⟩

theorem Frame.opened (h : Frame k a) (cost : a.level d ≤ k+1) :
    Frame k (openAt u d a) ∧ (openAt u d a).face.rightLen = a.face.rightLen := by
  induction a generalizing d with
  | atom | ref => contradiction
  | all _ p => exact p h cost
  | arr a b =>
    have v : (k ≤ a.rightLen ∨ internal 0 (openAt u d a)) ∧
        (openAt u d a).rightLen = a.rightLen := by
      rcases h.1 with l | i
      · refine ⟨.inl l, deepEnd a ?_⟩
        simp only [level,forkCost] at cost
        split at cost <;> omega
      · obtain ⟨s,e⟩ := i.opened (u := u) (Nat.zero_le d)
        exact ⟨.inr s,e⟩
    rw [openAt,Frame,face,face,v.2]
    exact ⟨⟨v.1,Nat.le_trans h.2 (lenOpen b)⟩,rfl⟩

end FrontierResearch.Ty

namespace FrontierResearch
open Ty

/-- A head receiving k arguments. Nothing is assumed about the arguments. -/
inductive Feed : Nat → Nat → Term → Prop where
  | start : Feed i 0 (.var i)
  | push : Feed i k f → Feed i (k+1) (.app f t)

theorem Feed.bound (s : Feed i k t) (h : Deriv n Γ t b) (e : Γ[i]? = some a) :
    a.rightLen ≤ b.rightLen + k ∧
      ∀ x, ends x a → ends x b ∧ a.rightLen = b.rightLen + k := by
  induction h generalizing k with
  | var f =>
    cases s
    rw [e] at f
    cases f
    exact ⟨Nat.le_refl _,fun _ v => ⟨v,rfl⟩⟩
  | lam => cases s
  | app _ _ l _ =>
    cases s with
    | push p =>
      obtain ⟨le,w⟩ := l p e
      simp only [rightLen,ends] at le w
      exact ⟨by omega,fun x q => ⟨(w x q).1,by have := (w x q).2; omega⟩⟩
  | gen f _ l =>
    obtain ⟨le,w⟩ := l s e
    rw [rightLen,lenClose]
    exact ⟨le,fun x q => ⟨(w x q).1.close (q.fresh (f a (List.mem_of_getElem? e))),(w x q).2⟩⟩
  | @inst _ _ b u _ _ _ l =>
    obtain ⟨le,w⟩ := l s e
    refine ⟨Nat.le_trans le (Nat.add_le_add_right (lenOpen b) _),?_⟩
    intro x q
    obtain ⟨v,r⟩ := w x q
    obtain ⟨t,j⟩ := ends.opened (a := b) (u := u) (d := 0) v
    exact ⟨t,by rw [j]; exact r⟩

/-- p lambdas, then return the outcome of feeding k arguments to i. -/
inductive ReturnCall : Nat → Nat → Nat → Term → Prop where
  | done : Feed i k t → ReturnCall i k 0 t
  | later : ReturnCall (i+1) k p t → ReturnCall i k (p+1) (.lam t)

theorem ReturnCall.bound (s : ReturnCall i k p t) (h : Deriv n Γ t b) (e : Γ[i]? = some a) :
    a.rightLen + p ≤ b.rightLen + k ∧ (∀ x, ends x a → k ≤ a.rightLen) := by
  induction s generalizing Γ b with
  | done f =>
    obtain ⟨l,m⟩ := f.bound h e
    exact ⟨l,fun x r => (m x r).2.symm ▸ Nat.le_add_left _ _⟩
  | @later i k p t s ih =>
    generalize eq : Term.lam t = u at h
    induction h with
    | var | app => cases eq
    | lam _ d =>
      cases eq
      obtain ⟨l,w⟩ := ih d (by exact e)
      exact ⟨by rw [rightLen]; omega,w⟩
    | gen _ _ l =>
      rw [rightLen,lenClose]
      exact l e eq
    | @inst _ _ b u _ _ _ l =>
      obtain ⟨v,w⟩ := l e eq
      exact ⟨Nat.le_trans v (Nat.add_le_add_right (lenOpen b) _),w⟩

theorem ReturnCall.frameLe (s : ReturnCall 0 k p t) (le : k ≤ p)
    (h : Deriv (k+1) Γ (.lam t) b) : Frame k b := by
  generalize eq : Term.lam t = u at h
  induction h with
  | var | app => cases eq
  | lam c d =>
    cases eq
    obtain ⟨l,w⟩ := s.bound d rfl
    refine ⟨?_,by omega⟩
    rcases terminal c with v | ⟨x,p⟩
    · exact .inr v
    · exact .inl (w _ p)
  | gen _ _ l => exact (Frame.close (l eq)).1
  | @inst _ _ b _ _ cost _ l => exact (Frame.opened (a := b) (l eq) cost).1

theorem ReturnCall.frame (s : ReturnCall 0 k k t) (h : Deriv (k+1) Γ (.lam t) b) : Frame k b :=
  s.frameLe (Nat.le_refl _) h

theorem Ty.Frame.lengthGap (p : Frame k a) : a.face.rightLen < a.rightLen := by
  induction a with
  | atom | ref => contradiction
  | arr => exact Nat.lt_succ_of_le p.2
  | all _ q => exact q p

theorem frameUse (p : Frame k a) (e : Γ[i]? = some a) (h : Deriv (k+1) Γ (.var i) b) :
    Frame k b ∧ b.face.rightLen = a.face.rightLen := by
  generalize eq : Term.var i = t at h
  induction h with
  | var v => cases eq; rw [e] at v; cases v; exact ⟨p,rfl⟩
  | app | lam => cases eq
  | @gen x _ _ _ _ _ l =>
    obtain ⟨q,v⟩ := l e eq
    obtain ⟨s,r⟩ := q.close (x := x) (d := 0)
    exact ⟨s,r.trans v⟩
  | @inst _ _ b u _ cost _ l =>
    obtain ⟨q,v⟩ := l e eq
    obtain ⟨s,r⟩ := Frame.opened (a := b) (u := u) q cost
    exact ⟨s,r.trans v⟩

theorem Ty.Frame.noSelf (p : Frame k a) (e : Γ[i]? = some a)
    (h : Deriv (k+1) Γ (.app (.var i) (.var i)) b) : False := by
  obtain ⟨x,_,f,u⟩ := appParts h
  have hz : x.rightLen = a.face.rightLen := (frameUse p e f).2
  have hx : a.rightLen ≤ x.rightLen := (Feed.start.bound u e).1
  have lt := p.lengthGap
  omega

theorem SelfCall.excludes (s : SelfCall i t) (h : Deriv (k+1) Γ t b)
    (e : Γ[i]? = some a) (p : Frame k a) : False := by
  induction h generalizing i with
  | var => cases s
  | lam _ _ l => cases s with | under q => exact l q e
  | app f t l r =>
    cases s with
    | here => exact p.noSelf e (.app f t)
    | left q => exact l q e
    | right q => exact r q e
  | gen _ _ l | inst _ _ _ l => exact l s e

/-- Extra lambdas can only increase the length gap. -/
theorem callBarrierLe (s : SelfCall 0 m) (u : ReturnCall 0 k p t) (le : k ≤ p) :
    ¬ Typable (k+1) (.app (.lam m) (.lam t)) := by
  rintro ⟨Γ,_,c,h⟩
  obtain ⟨_,_,f,x⟩ := appParts h
  obtain ⟨_,p⟩ := normalize f c
  obtain ⟨_,v⟩ := normalize x c
  obtain ⟨_,_,_,_,l,o,g,_⟩ := p.decompose
  cases l with
  | lam _ _ d =>
    cases o
    rw [Ty.prune] at g
    cases g
    exact s.excludes d.forget rfl (u.frameLe le v.forget)

/-- k lambdas returning a k-argument call are too expensive for
any outer self-call at order k+1, even under other binders. -/
theorem callBarrier (s : SelfCall 0 m) (u : ReturnCall 0 k k t) :
    ¬ Typable (k+1) (.app (.lam m) (.lam t)) :=
  callBarrierLe s u (Nat.le_refl _)

end FrontierResearch
