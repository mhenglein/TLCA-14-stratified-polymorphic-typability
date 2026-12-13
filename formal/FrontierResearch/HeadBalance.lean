import FrontierResearch.TailEta
import FrontierResearch.Ground
import FrontierResearch.ColumnNecessary

namespace FrontierResearch.HeadBalance
open Ty Term Uniform Relay Switch

/-- A free final name cannot be generalized away while the head
assumption is present. Count the net change in result arrows exactly. -/
theorem length (s : ReturnCall i k p t) (h : Deriv n Γ t b) (e : Γ[i]? = some a)
    (z : ends x a) : ends x b ∧ a.rightLen + p = b.rightLen + k := by
  induction s generalizing Γ b with
  | done f => exact (f.bound h e).2 x z
  | @later i k p t s ih =>
    generalize eq : Term.lam t = u at h
    induction h with
    | var | app => cases eq
    | lam _ d =>
      cases eq
      obtain ⟨r,l⟩ := ih d (by exact e)
      exact ⟨r,by rw [rightLen]; omega⟩
    | gen f _ l =>
      obtain ⟨r,w⟩ := l e eq
      exact ⟨r.close (z.fresh (f a (List.mem_of_getElem? e))),by rw [rightLen,lenClose,w]⟩
    | @inst _ _ b u _ _ _ l =>
      obtain ⟨r,w⟩ := l e eq
      obtain ⟨g,d⟩ := ends.opened (a := b) (u := u) (d := 0) r
      exact ⟨g,by rw [d]; exact w⟩

theorem fixed (s : ReturnCall 0 k p t) (ne : p ≠ k) (i : Reduced n Γ ident b q)
    (v : Reduced n Γ (.lam t) b w) (c : Clean (.scope 0) Γ) : Frame r b := by
  generalize e : ident = u at i
  induction i generalizing w with
  | var | app => cases e
  | @lam a _ _ _ _ ca _ d =>
    cases e
    obtain ⟨l,f⟩ := Feed.bound (Feed.start (i := 0)) d.forget (a := a) rfl
    refine ⟨?_,l⟩
    rcases terminal ca with z | ⟨x,z⟩
    · exact .inr z
    · obtain ⟨_,h⟩ := bodyAt v
      have g := (length s h.forget (a := a) rfl z).2
      have y := (f x z).2
      omega
  | gen _ cost d ih =>
    obtain ⟨_,v'⟩ := reopen v c (d.forget.closed c) (of_decide_eq_true cost).2
    exact (Frame.close (ih v' c e)).1
  | inst h =>
    cases e
    exact (noOpenLambda h).elim

/-- No assumption on the trailing arguments, the context or the order. -/
theorem balance (s : ReturnCall 0 k p t) (d : Joint n dup ident (.lam t)) : p = k := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨Γ,a,_,c,f,i,v⟩ := d
  have le := Nat.le_succ n
  obtain ⟨_,g⟩ := normalize (f.mono le) c
  obtain ⟨_,l⟩ := normalize (i.mono le) c
  obtain ⟨_,r⟩ := normalize (v.mono le) c
  obtain ⟨_,body⟩ := bodyAt g
  exact (fixed s ne l r (pruneClean c)).noSelf rfl body.forget

theorem head (c : Scoped d t) (f : Final t) (a : arity t = 0) :
    ∃ i k, i < d ∧ Feed i k t := by
  induction t with
  | var i => exact ⟨i,0,c,.start⟩
  | lam => simp [arity] at a
  | app _ _ ih _ =>
    obtain ⟨i,k,e,s⟩ := ih c.1 (fun _ _ b => f (.fn b)) (noHeadLambda f)
    exact ⟨i,k+1,e,.push s⟩

/-- The first entry is fixed. The second ranges over *all* closed normal forms. -/
theorem unique (c : Scoped 0 v) (f : Final v) (d : Joint 2 dup ident v) : v = ident := by
  have z : ∀ t, Scoped 0 t → Final t → arity t = 0 → False := by
    intro t c f a
    obtain ⟨_,_,e,_⟩ := head c f a
    omega
  cases v with
  | var | app => exact (z _ c f rfl).elim
  | lam t =>
    have h := Tail.arityBound d
    obtain ⟨i,k,e,s⟩ := head (t := t) (d := 1) c (fun _ _ b => f (.body b)) (by omega)
    have hi : i = 0 := by omega
    subst i
    have hk := balance (.done s) d
    subst k
    cases s
    rfl

theorem atTwo (c : Scoped 0 v) (f : Final v) (k : Nat) :
    Typable 2 (test (k+1) dup ident v) ↔ v = ident := by
  constructor
  · exact fun h => unique c f ((Uniform.criterion (by decide) (by omega)).mp h)
  · rintro rfl
    exact (twin _ (by decide)).mpr ((identityDup _).mpr (by decide))


theorem runJoint (d : Joint n h u v) (s : Run u w) : Joint n h w v := by
  obtain ⟨_,r⟩ := s
  induction r with
  | nil => exact d
  | cons b _ ih => exact ih (d.step b)

/-- The receiver can reduce to D. The first entry can reduce to I.
Requiring a shared use before any of these reductions is essential. -/
theorem reduct (k : Nat) (d : Typable 2 (test (k+1) h u t))
    (a : Run h dup) (b : Run u ident) (s : Run t v) (c : Scoped 0 v) (f : Final v) :
    v = ident := by
  have j := (Uniform.criterion (by decide) (by omega)).mp d
  exact unique c f (runJoint (runJoint (Column.reduceTogether j a) b).swap s).swap

theorem controls :
    Typable 2 (test 1 dup ident ident) ∧
    ¬ Typable 2 (test 1 dup ident dup) ∧
    ¬ Typable 2 (test 1 dup ident (constant 0)) ∧
    Typable 2 (test 0 dup ident (constant 0)) ∧
    Typable 3 (test 1 dup ident (constant 0)) ∧
    ¬ Typable 2 (test 1 dup ident (eta 1)) := by
  have i : Typable 2 ident := ⟨[],_,by simp [Clean],projectionType 0 2⟩
  refine ⟨(twin _ (by decide)).mpr ((identityDup _).mpr (by decide)),?_,?_,?_,?_,?_⟩
  · rw [atTwo (v := dup) (by exact ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩) Final.dup]
    intro h
    cases h
  · rw [atTwo (v := constant 0) (by exact Nat.zero_lt_succ 1) (Final.lam (Final.lam Final.var))]
    intro h
    cases h
  · exact (independent (k := 0) (n := 2) (by decide)).mpr ⟨i,(constantDup _ _).mpr (by decide)⟩
  · exact (Tail.etaSwitch (n := 3) (by decide) 1 0).mpr (.inl (by decide))
  · rw [atTwo (v := eta 1) (by exact ⟨Nat.lt_succ_self 1,Nat.zero_lt_succ 1⟩) (etaFinal 1)]
    intro h
    cases h

end FrontierResearch.HeadBalance
