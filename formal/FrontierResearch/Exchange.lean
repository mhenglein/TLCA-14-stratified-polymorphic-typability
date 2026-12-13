import FrontierResearch.Buried

namespace FrontierResearch.Ty

/-- Remove the outer quantifiers only. Keep every binder of the domain. -/
def input : Ty → Ty
  | .all t => t.input
  | .arr a _ => a
  | t => t

theorem inputClose (a : Ty) (z : a.face.ok (.fresh x)) :
    (a.close x d).input = a.input := by
  induction a generalizing d with
  | all _ h => exact h (d := d+1) z
  | arr => exact noClose z
  | atom i => rw [noClose (a := .atom i) z]
  | ref => rfl

theorem inputOpen (a : Ty) (z : a.face.level d = 0) :
    (openAt u d a).input = a.input := by
  induction a generalizing d with
  | all _ h => exact h (d := d+1) z
  | arr => exact noHit _ _ z
  | atom => rfl
  | ref i => rw [noHit (.ref i) _ z]

end FrontierResearch.Ty

namespace FrontierResearch
open Ty

/-- Two calls to a locked variable must accept exactly the same type,
including quantifiers on that type. -/
theorem sameInput (h : Deriv n Γ (.var i) b) (c : Clean (.scope 0) Γ)
    (e : Γ[i]? = some a) (l : Locked n a) : b.input = a.input := by
  generalize eq : Term.var i = t at h
  induction h with
  | var v => cases eq; rw [e] at v; cases v; rfl
  | app | lam => cases eq
  | @gen x Γ t b f d ih =>
    cases eq
    have m := (lockedUse d c e l).2.2.2 x (f a (List.mem_of_getElem? e))
    exact (inputClose b m (d := 0)).trans (ih c e rfl)
  | @inst _ _ b u d le _ ih =>
    cases eq
    have p := (lockedUse d c e l).1
    exact (inputOpen b (p.2 le)).trans (ih c e rfl)

/-- Pick a call of variable zero anywhere along application edges.
Change only its first argument. Neither the original nor the new input
is restricted to a value or to a closed term. -/
inductive Route (u v : Term) : Term → Term → Prop where
  | atCall : Route u v (.app (.var 0) u) (.app (.var 0) v)
  | left : Route u v t r → Route u v (.app t b) (.app r b)
  | right : Route u v t r → Route u v (.app b t) (.app b r)

theorem Route.flip (s : Route u v t r) : Route v u r t := by
  induction s with
  | atCall => exact .atCall
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Route.replace (s : Route u v t r) (h : Deriv n Γ t b)
    (c : Clean (.scope 0) Γ) (e : Γ[0]? = some a) (l : Locked n a) :
    Deriv n Γ u a.input ∧ (Deriv n Γ v a.input → Deriv n Γ r b) := by
  induction h generalizing r with
  | var | lam => cases s
  | app f x p q =>
    cases s with
    | atCall =>
      have w := sameInput f c e l
      rw [← w]
      exact ⟨x,fun d => .app f d⟩
    | left z =>
      obtain ⟨d,i⟩ := p z c e
      exact ⟨d,fun y => .app (i y) x⟩
    | right z =>
      obtain ⟨d,i⟩ := q z c e
      exact ⟨d,fun y => .app f (i y)⟩
  | gen fresh _ ih =>
    obtain ⟨d,i⟩ := ih s c e
    exact ⟨d,fun y => .gen fresh (i y)⟩
  | inst _ k cl ih =>
    obtain ⟨d,i⟩ := ih s c e
    exact ⟨d,fun y => .inst (i y) k cl⟩

/-- Swap two disjoint first arguments. The paths may meet at any
application in the body, with no intervening lambda on either path. -/
inductive Exchange : Term → Term → Prop where
  | both : Route u v s a → Route v u t b → Exchange (.app s t) (.app a b)
  | left : Exchange t r → Exchange (.app t b) (.app r b)
  | right : Exchange t r → Exchange (.app b t) (.app b r)

theorem Exchange.flip (s : Exchange t r) : Exchange r t := by
  induction s with
  | both a b => exact .both a.flip b.flip
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Exchange.keep (s : Exchange t r) (h : Deriv n Γ t b)
    (c : Clean (.scope 0) Γ) (e : Γ[0]? = some a) (l : Locked n a) :
    Deriv n Γ r b := by
  induction h generalizing r with
  | var | lam => cases s
  | app f x p q =>
    cases s with
    | both z w =>
      obtain ⟨d,i⟩ := z.replace f c e l
      obtain ⟨h,j⟩ := w.replace x c e l
      exact .app (i h) (j d)
    | left z => exact .app (p z c e) x
    | right z => exact .app f (q z c e)
  | gen fresh _ ih => exact .gen fresh (ih s c e)
  | inst _ k cl ih => exact .inst (ih s c e) k cl

/-- An untyped permutation step in any surrounding context. The only
order test compares n to the arity k+1 of the actual projection. -/
inductive SwapStep (n : Nat) : Term → Term → Prop where
  | root : n ≤ k+1 → Exchange t r →
      SwapStep n (.app (.lam t) (first k)) (.app (.lam r) (first k))
  | body : SwapStep n t r → SwapStep n (.lam t) (.lam r)
  | fn : SwapStep n t r → SwapStep n (.app t b) (.app r b)
  | arg : SwapStep n t r → SwapStep n (.app b t) (.app b r)

theorem SwapStep.flip (s : SwapStep n t r) : SwapStep n r t := by
  induction s with
  | root l z => exact .root l z.flip
  | body _ ih => exact .body ih
  | fn _ ih => exact .fn ih
  | arg _ ih => exact .arg ih

theorem Reduced.swap (h : Reduced n Γ t a q) (c : Clean (.scope 0) Γ)
    (s : SwapStep n t r) : Deriv n Γ r a := by
  induction h generalizing r with
  | var => cases s
  | lam cl _ _ ih =>
    cases s with
    | body z => exact .lam cl (ih (by simp [Clean,cl]; exact c) z)
  | app f x y w =>
    cases s with
    | fn z => exact .app (y c z) x.forget
    | arg z => exact .app f.forget (w c z)
    | root le ex =>
      obtain ⟨_,_,_,_,b,o,g,_⟩ := f.decompose
      cases b with
      | lam cl _ d =>
        cases o
        cases g
        have lock := (firstLocked x.forget c le).2
        exact .app (.lam cl (ex.keep d.forget (by simp [Clean,cl]; exact c) rfl lock)) x.forget
  | gen fresh _ _ ih => exact .gen fresh (ih c s)
  | inst _ k cl _ ih => exact .inst (ih c s) k cl

theorem Typable.swap (h : Typable n t) (s : SwapStep n t r) : Typable n r := by
  obtain ⟨_,_,c,d⟩ := h
  obtain ⟨_,w⟩ := normalize d c
  exact ⟨_,_,pruneClean c,w.swap (pruneClean c) s⟩

theorem SwapStep.iff (s : SwapStep n t r) : Typable n t ↔ Typable n r :=
  ⟨fun d => d.swap s,fun d => d.swap s.flip⟩

end FrontierResearch
