import FrontierResearch.BatchValue

/-! Every forwarding can expose its whole source prefix and rebuild its
whole target prefix. A polymorphic value passed on unchanged is included. -/
namespace FrontierResearch.Fixed
open Ty

theorem joinOpen (p : Opens n a b i) (q : Opens n b r j) :
    Opens n a r (j+i) := by
  induction p with
  | nil => exact q
  | step cost c h _ ih => exact .step cost c h (ih q)

theorem joinClose (p : Closes n Γ a b i) (q : Closes n Γ b r j) :
    Closes n Γ a r (i+j) := by
  induction q with
  | nil => exact p
  | step fresh cost _ ih => exact .step fresh cost ih

theorem closeCount (p : Closes n Γ a b i) : b.leading = a.leading + i := by
  induction p with
  | nil => rfl
  | step _ _ _ ih => simp only [leading,leadingClose,ih,Nat.add_succ]

theorem openCount (p : Opens n a b i) (h : Trim n a) :
    a.leading ≤ b.leading + i := by
  induction p with
  | nil => exact Nat.le_refl _
  | @step u a b i _ c m _ ih =>
    have le := ih (h.2.openAt c m)
    by_cases e : a = .ref 0
    · subst a
      simp only [leading]
      omega
    · rw [leadingOpen h.2 e] at le
      exact Nat.succ_le_succ le

/-- Open every remaining binder at a fresh atom. Closing the very same
atoms in reverse recovers the original value, even in an open context. -/
theorem restore (Γ : List Ty) (h : Trim n a) (c : Closed a) :
    ∃ r, r.leading = 0 ∧ Opens n a r a.leading ∧ Closes n Γ r a a.leading := by
  suffices ∀ k, a.leading = k →
      ∃ r, r.leading = 0 ∧ Opens n a r k ∧ Closes n Γ r a k from this _ rfl
  intro k
  induction k generalizing a with
  | zero => intro z; exact ⟨a,z,.nil,.nil⟩
  | succ k ih =>
    cases a with
    | atom | ref | arr => simp [leading]
    | all b =>
      intro e
      obtain ⟨x,f⟩ := pickFresh (b :: Γ)
      have fb := f b List.mem_cons_self
      have fg : Clean (.fresh x) Γ := fun _ m => f _ (List.mem_cons_of_mem _ m)
      let p := openAt (.atom x) 0 b
      have ep : p.close x 0 = b := Batch.closeAfterOpen _ fb
      have lk : p.leading = k := by
        rw [← leadingClose (x := x) (d := 0),ep]
        exact Nat.succ.inj e
      have ca : Closed (.atom x) := True.intro
      have tr : Trim n (.atom x) := True.intro
      obtain ⟨r,z,o,l⟩ := ih (a := p) (h.2.openAt ca tr) (scopeOpen c ca) lk
      refine ⟨r,z,.step h.1.2 ca tr o,?_⟩
      have liveP : live n (p.close x 0) := by
        rw [ep]
        exact decide_eq_true h.1
      have final := Closes.step fg liveP l
      rwa [ep] at final

/-- The midpoint is always a leaf or an arrow. There is no choice of
prefix length once the endpoints are fixed. -/
theorem through (p : Opens n a b i) (q : Closes n Γ b t j)
    (c : Closed a) (h : Trim n a) :
    ∃ r, r.leading = 0 ∧ Opens n a r a.leading ∧ Closes n Γ r t t.leading := by
  obtain ⟨cb,hb⟩ := p.keep c h
  obtain ⟨r,z,o,l⟩ := restore Γ hb cb
  obtain ⟨k,short,le⟩ := (joinOpen p o).compress c h
  have ge := openCount short h
  have len : k = a.leading := by omega
  rw [len] at short
  exact ⟨r,z,short,by rw [closeCount q]; exact joinClose l q⟩

/-- The normal form works with the original input and result, not
only up to some substitution or change of environment. -/
theorem fullBlock (d : Reduced n Γ t b flag) (c : Clean (.scope 0) Γ)
    (h : TrimEnv n Γ) :
    ∃ a r, Core n Γ t a ∧ r.leading = 0 ∧ Opens n a r a.leading ∧
      Closes n Γ r b b.leading ∧ a.leading ≤ blockLimit n ∧ b.leading ≤ blockLimit n := by
  obtain ⟨a,u,i,j,f,p,q,_⟩ := d.decompose
  have ha := f.reduced.trim h
  obtain ⟨r,z,l,s⟩ := through p q (f.reduced.forget.closed c) ha
  exact ⟨a,r,f,z,l,s,leadingBound ha,leadingBound (d.trim h)⟩

theorem readOpen (o : Opens n a b i) (d : Deriv n Γ t a) : Deriv n Γ t b := by
  induction o with
  | nil => exact d
  | step cost c _ _ ih => exact ih (.inst d cost c)

theorem readClose (q : Closes n Γ a b i) (d : Deriv n Γ t a) : Deriv n Γ t b := by
  induction q with
  | nil => exact d
  | step fresh _ _ ih => exact .gen fresh ih

theorem fullBlockBack (f : Core n Γ t a) (p : Opens n a r a.leading)
    (q : Closes n Γ r b b.leading) : Deriv n Γ t b :=
  readClose q (readOpen p f.reduced.forget)

end FrontierResearch.Fixed
