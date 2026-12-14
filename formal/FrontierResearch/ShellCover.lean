import FrontierResearch.ShellMatch

namespace FrontierResearch.Shell
open Term

def Named (r : Term × Term → Prop) (t : Term) := ∃ u, r (t,u)

/-- These are literal left sides, before substitution. -/
def Catches (r : Term × Term → Prop) (j k : Nat) :=
  Named r (receiver j) ∨ Named r (first k) ∨ Named r (challenge j k) ∨
  (∃ i, Named r (.app (receiver j) (.var i))) ∨
  (∃ i, Named r (.app (.var i) (first k))) ∨
  (∃ i, Named r (.app (.var i) (delay i j)))

variable {t : Term} {r : Term × Term → Prop}

theorem notQuiet (h : r (t,b)) (q : Quiet c r t) : False := by
  have x := Hit.use h Term.var
  have e : t.subst Term.var = t := by
    simpa only [renId] using undoRen t (ρ := id) (σ := Term.var) (fun _ => rfl)
  rw [e] at x
  exact q _ (.inr x)

theorem notVar (ok : Admits (m+2) c r) (h : r (t,b)) (e : ∃ i, t = .var i) : False := by
  obtain ⟨i,rfl⟩ := e
  exact notQuiet h (noDelay ok i 0)

theorem varPattern (e : t.subst σ = .var i) : ∃ l, t = .var l ∧ σ l = .var i := by
  cases t with
  | var j => exact ⟨j,rfl,e⟩
  | app | lam => cases e

theorem onBody (ok : Admits (m+2) c r) (h : Hit r (inside j) u) :
    ∃ i, Named r (.app (.var i) (delay i j)) := by
  generalize e : inside j = a at h
  cases h with
  | fn h =>
    cases e
    exact (noDelay ok 0 0 _ (.inr h)).elim
  | arg h =>
    cases e
    exact (noDelay ok 0 j _ (.inr h)).elim
  | under => cases e
  | @use t b g σ =>
    cases t with
    | var i => exact (notVar ok g ⟨i,rfl⟩).elim
    | lam => cases e
    | app f y =>
      obtain ⟨l,a⟩ := app.inj e.symm
      obtain ⟨i,rfl,d⟩ := varPattern l
      obtain ⟨p,k,rfl⟩ := matchDelay a
      by_cases ne : i = p
      · subst p
        rw [held,d] at a
        have z : arity (hold k (.var 0)) = k := by
          clear a g e
          induction k with
          | zero => rfl
          | succ k ih => rw [hold,Term.discard,arity,shift,arityRen,ih]
        rw [a,delayArity] at z
        subst k
        exact ⟨i,b,g⟩
      · exact (notQuiet g (noCall ok ne _)).elim

theorem onReceiver (ok : Admits (m+2) c r) (h : Hit r (receiver j) u) :
    Named r (receiver j) ∨ ∃ i, Named r (.app (.var i) (delay i j)) := by
  generalize e : receiver j = a at h
  cases h with
  | fn | arg => cases e
  | under h => cases e; exact .inr (onBody ok h)
  | use g σ =>
    rcases matchReceiver e.symm with q | rfl
    · exact (notVar ok g q).elim
    · rw [← e]; exact .inl ⟨_,g⟩

theorem onProjection (ok : Admits (m+2) c r) (h : Hit r (first k) u) :
    Named r (first k) := by
  generalize e : first k = a at h
  cases h with
  | fn | arg => cases e
  | under h => cases e; exact (noDelay ok 0 k _ (.inr h)).elim
  | use g σ =>
    rcases matchFirst e.symm with q | rfl
    · exact (notVar ok g q).elim
    · rw [← e]; exact ⟨_,g⟩

theorem mustMatch (ok : Admits (m+2) c r) (h : Hit r (challenge j k) u) :
    Catches r j k := by
  unfold Catches
  generalize e : challenge j k = a at h
  cases h with
  | under => cases e
  | fn h =>
    cases e
    rcases onReceiver ok h with p | p
    · exact .inl p
    · exact .inr (.inr (.inr (.inr (.inr p))))
  | arg h => cases e; exact .inr (.inl (onProjection ok h))
  | @use t b g σ =>
    cases t with
    | var i => exact (notVar ok g ⟨i,rfl⟩).elim
    | lam => cases e
    | app f y =>
      obtain ⟨l,a⟩ := app.inj e.symm
      right; right
      rcases matchReceiver l with ⟨i,rfl⟩ | rfl <;>
        rcases matchFirst a with ⟨x,rfl⟩ | rfl
      · have ne : i ≠ x := by
          rintro rfl
          have eq := l.symm.trans a
          cases k <;> cases eq
        exact (notQuiet g (noCall ok ne 0)).elim
      · exact .inr (.inr (.inl ⟨i,b,g⟩))
      · exact .inr (.inl ⟨x,b,g⟩)
      · rw [← e]; exact .inl ⟨b,g⟩

end FrontierResearch.Shell
