import FrontierResearch.Buried
import FrontierResearch.Ground

namespace FrontierResearch.Silent
open Term

/-! A term-only observation for the hidden argument experiment. -/

def Shape : Term → Term → Prop
  | .var _, .var _ => True
  | .lam a, .lam b => Shape a b
  | .app f a, .app g b => Shape f g ∧ Shape a b
  | _, _ => False

def Uses (i : Nat) : Term → List (List Side)
  | .var j => if i = j then [[]] else []
  | .lam t => (Uses (i+1) t).map (List.cons .body)
  | .app f a =>
      (Uses i f).map (List.cons .fn) ++ (Uses i a).map (List.cons .arg)

def At : Term → List Side → Option Term
  | t, [] => some t
  | .lam t, .body :: p => At t p
  | .app f _, .fn :: p => At f p
  | .app _ a, .arg :: p => At a p
  | _, _ => none

def RedexUses (t : Term) (p : List Side) : Option (List (List Side)) :=
  match At t p with
  | some (.app (.lam b) _) => some (Uses 0 b)
  | _ => none

theorem outsideEmpty (h : Scoped d t) (le : d ≤ i) : Uses i t = [] := by
  induction t generalizing d i with
  | var j =>
    simp [Uses, Nat.ne_of_gt (Nat.lt_of_lt_of_le h le)]
  | lam t ih =>
    simp [Uses, ih (d := d+1) h (Nat.succ_le_succ le)]
  | app f a ihf iha =>
    simp [Uses, ihf h.1 le, iha h.2 le]

theorem scopedUses (h : Scoped d t) :
    ∀ i, Uses (i+d) t = [] := by
  intro i
  exact outsideEmpty h (by omega)

theorem firstScoped (k : Nat) : Scoped 0 (first k) := by
  unfold first
  have delayScoped : ∀ i k, Scoped (i+1) (delay i k) := by
    intro i k
    induction k generalizing i with
    | zero => simp [delay, Scoped]
    | succ k ih => exact ih (i := i+1)
  exact delayScoped 0 k

theorem wrappedIdentScoped (k : Nat) : Scoped 0 (wrap k ident) := by
  have identScoped : ∀ d, Scoped d ident := by
    intro d
    simp [ident, Scoped]
  have wrapped : ∀ d k, Scoped d (wrap k ident) := by
    intro d k
    induction k generalizing d with
    | zero => exact identScoped d
    | succ k ih => exact ih (d := d+1)
  exact wrapped 0 k

theorem firstWrappedShape (k : Nat) : Shape (first k) (wrap k ident) := by
  have dshape : ∀ i k, Shape (delay i (k+1)) (wrap k ident) := by
    intro i k
    induction k generalizing i with
    | zero => simp [delay, wrap, ident, Shape]
    | succ k ih =>
      simp only [delay, wrap, Shape]
      exact ih (i := i+1)
  cases k with
  | zero => simp [first, wrap, ident, delay, Shape]
  | succ k =>
    simp only [first, delay, wrap, Shape]
    exact dshape 0 k

inductive HoleRel (u v : Term) : Term → Term → Prop where
  | hole : HoleRel u v u v
  | var (i : Nat) : HoleRel u v (.var i) (.var i)
  | lam {a b : Term} : HoleRel u v a b → HoleRel u v (.lam a) (.lam b)
  | app {f g a b : Term} :
      HoleRel u v f g → HoleRel u v a b → HoleRel u v (.app f a) (.app g b)

theorem HoleRel.shape (huv : Shape u v) (h : HoleRel u v a b) : Shape a b := by
  induction h with
  | hole => exact huv
  | var => trivial
  | lam _ ih => exact ih
  | app _ _ ihf iha => exact ⟨ihf,iha⟩

theorem HoleRel.usesEq (hu : ∀ i, Uses i u = []) (hv : ∀ i, Uses i v = [])
    (h : HoleRel u v a b) : ∀ i, Uses i a = Uses i b := by
  induction h with
  | hole => exact fun i => (hu i).trans (hv i).symm
  | var j => intro i; simp [Uses]
  | lam _ ih => intro i; simp [Uses, ih (i+1)]
  | app _ _ ihf iha => intro i; simp [Uses, ihf i, iha i]

theorem HoleRel.ren
    (hu : ∀ ρ, u.ren ρ = u) (hv : ∀ ρ, v.ren ρ = v)
    (h : HoleRel u v a b) : ∀ ρ, HoleRel u v (a.ren ρ) (b.ren ρ) := by
  induction h with
  | hole => intro ρ; simpa [hu ρ, hv ρ] using (HoleRel.hole : HoleRel u v u v)
  | var j => intro ρ; exact .var (ρ j)
  | lam _ ih => intro ρ; simpa only [Term.ren] using .lam (ih (Term.liftIndex ρ))
  | app _ _ ihf iha => intro ρ; simpa only [Term.ren] using .app (ihf ρ) (iha ρ)

theorem HoleRel.subst
    (hur : ∀ ρ, u.ren ρ = u) (hvr : ∀ ρ, v.ren ρ = v)
    (hu : ∀ σ, u.subst σ = u) (hv : ∀ σ, v.subst σ = v)
    (h : HoleRel u v a b) {σ τ : Nat → Term}
    (e : ∀ i, HoleRel u v (σ i) (τ i)) :
    HoleRel u v (a.subst σ) (b.subst τ) := by
  revert σ τ
  induction h with
  | hole =>
    intro σ τ e
    simpa [hu σ, hv τ] using (HoleRel.hole : HoleRel u v u v)
  | var j =>
    intro σ τ e
    cases j with
    | zero => simpa only [Term.subst, single] using e 0
    | succ j => simpa only [Term.subst] using e (j+1)
  | lam _ ih =>
    intro σ τ e
    simp only [Term.subst]
    apply HoleRel.lam
    apply ih
    intro i
    cases i with
    | zero => exact .var 0
    | succ i =>
      simpa only [liftTerms] using (e i).ren hur hvr Nat.succ
  | app _ _ ihf iha =>
    intro σ τ e
    simpa only [Term.subst] using
      HoleRel.app (ihf (e := e)) (iha (e := e))

theorem firstRenInvariant (k : Nat) : ∀ ρ, (first k).ren ρ = first k :=
  firstRen k

theorem wrappedIdentRenInvariant (k : Nat) :
    ∀ ρ, (wrap k ident).ren ρ = wrap k ident := by
  intro ρ
  have hi : ∀ ρ, ident.ren ρ = ident := by
    intro ρ
    simp [ident, Term.ren, Term.liftIndex]
  exact wrapRen _ hi k ρ

theorem firstSubstAny (k : Nat) : ∀ σ, (first k).subst σ = first k := by
  intro σ
  exact Scoped.keepSub (firstScoped k) (by simp)

theorem wrappedIdentSubstAny (k : Nat) :
    ∀ σ, (wrap k ident).subst σ = wrap k ident := by
  intro σ
  exact Scoped.keepSub (wrappedIdentScoped k) (by simp)

theorem firstSubst (k : Nat) (u : Term) :
    (first k).subst (single u) = first k := by
  exact firstSubstAny k (single u)

theorem wrappedIdentSubst (k : Nat) (u : Term) :
    (wrap k ident).subst (single u) = wrap k ident := by
  exact wrappedIdentSubstAny k (single u)

theorem firstFinal (k : Nat) : Final (first k) := (delayFinal 0 k).lam

theorem wrappedIdentFinal (k : Nat) : Final (wrap k ident) :=
  wrapFinal (Final.lam Final.var) k

theorem identSubst (t : Term) : ident.subst (single t) = ident := by
  rfl

theorem delaySubstInvariant (i k : Nat) (u : Term)
    (hu : ∀ ρ, u.ren ρ = u) (σ : Nat → Term) (e : σ i = u) :
    (delay i k).subst σ = wrap k u := by
  induction k generalizing i σ with
  | zero => exact e
  | succ k ih =>
    rw [delay, subst, wrap]
    exact congrArg Term.lam (ih (i := i+1) (σ := liftTerms σ) (by
      rw [liftTerms, e]
      simpa only [Term.shift] using hu Nat.succ))

def qbody (u r : Term) : Term := .app (.app (.var 1) (.app (.var 0) u)) r

def shell (k : Nat) (u r : Term) : Term :=
  .lam (.app (.lam ident) (.app (.lam (.app (.app (.var 1) (.app (.var 0) u)) r)) (first k)))

def q0 (k : Nat) (u r : Term) : Term :=
  .app (.lam (qbody u r)) (first k)

def q1 (k : Nat) (u s : Term) : Term :=
  .app (.app (.var 0) (.app (first k) u)) s

def q2 (k : Nat) (u s : Term) : Term :=
  .app (.app (.var 0) (wrap k u)) s

def envelope (q : Term) : Term := .lam (.app (.lam ident) q)

def endpoint : Term := .lam ident

theorem shell_eq (k : Nat) (u r : Term) : shell k u r = envelope (q0 k u r) := rfl

inductive Protected (k : Nat) : Term → Term → Prop where
  | before (r : Term) :
      Protected k (envelope (q0 k (first k) r))
        (envelope (q0 k (wrap k ident) r))
  | middle (s : Term) :
      Protected k (envelope (q1 k (first k) s))
        (envelope (q1 k (wrap k ident) s))
  | after (s : Term) :
      Protected k (envelope (q2 k (first k) s))
        (envelope (q2 k (wrap k ident) s))

def Rel (k : Nat) (a b : Term) : Prop := a = b ∨ Protected k a b

theorem qbodySubstFirst (k : Nat) (r : Term) :
    (qbody (first k) r).subst (single (first k)) =
      q1 k (first k) (r.subst (single (first k))) := by
  change Term.app (Term.app (.var 0)
      (Term.app (first k) ((first k).subst (single (first k)))))
      (r.subst (single (first k))) = _
  rw [firstSubst]
  rfl

theorem qbodySubstWrapped (k : Nat) (r : Term) :
    (qbody (wrap k ident) r).subst (single (first k)) =
      q1 k (wrap k ident) (r.subst (single (first k))) := by
  change Term.app (Term.app (.var 0)
      (Term.app (first k) ((wrap k ident).subst (single (first k)))))
      (r.subst (single (first k))) = _
  rw [wrappedIdentSubst]
  rfl

theorem qcallFirst (k : Nat) :
    (delay 0 k).subst (single (first k)) = wrap k (first k) :=
  delaySubstInvariant 0 k (first k) (firstRenInvariant k) _ rfl

theorem qcallWrapped (k : Nat) :
    (delay 0 k).subst (single (wrap k ident)) = wrap k (wrap k ident) :=
  delaySubstInvariant 0 k (wrap k ident) (wrappedIdentRenInvariant k) _ rfl

theorem qbodyStep (hu : Final u) (h : Beta (qbody u r) p t) :
    ∃ p' r', p = .arg :: p' ∧ Beta r p' r' ∧ t = qbody u r' := by
  unfold qbody at h
  cases h with
  | arg h => exact ⟨_,_,rfl,h,rfl⟩
  | fn h =>
    cases h with
    | arg h =>
      cases h with
      | arg h => exact (hu h).elim
      | fn h => cases h
    | fn h => cases h

theorem q0Step (k : Nat) (hu : Final u) (h : Beta (q0 k u r) p t) :
    (p = [] ∧ t = (qbody u r).subst (single (first k))) ∨
      ∃ p' r', p = .fn :: .body :: .arg :: p' ∧
        Beta r p' r' ∧ t = q0 k u r' := by
  unfold q0 at h
  cases h with
  | root => exact .inl ⟨rfl,rfl⟩
  | arg h => exact (firstFinal k h).elim
  | fn h =>
    cases h with
    | body h =>
      obtain ⟨p',r',ep,hr,et⟩ := qbodyStep hu h
      exact .inr ⟨p',r',by simp [ep],hr,by simp [q0,et]⟩

theorem q1Step (k : Nat) (hu : Final u)
    (hc : (delay 0 k).subst (single u) = wrap k u)
    (h : Beta (q1 k u s) p t) :
    (∃ p' s', p = .arg :: p' ∧ Beta s p' s' ∧ t = q1 k u s') ∨
      (p = [.fn, .arg] ∧ t = q2 k u s) := by
  unfold q1 at h
  cases h with
  | arg h => exact .inl ⟨_,_,rfl,h,rfl⟩
  | fn h =>
    cases h with
    | arg h =>
      cases h with
      | root =>
        refine .inr ⟨rfl,?_⟩
        rw [hc]
        rfl
      | fn h =>
        cases h with
        | body h => exact (delayFinal 0 k h).elim
      | arg h => exact (hu h).elim
    | fn h => cases h

theorem q2Step (k : Nat) (hu : Final u) (h : Beta (q2 k u s) p t) :
    ∃ p' s', p = .arg :: p' ∧ Beta s p' s' ∧ t = q2 k u s' := by
  unfold q2 at h
  cases h with
  | arg h => exact ⟨_,_,rfl,h,rfl⟩
  | fn h =>
    cases h with
    | arg h => exact (wrapFinal hu k h).elim
    | fn h => cases h

theorem envelopeStep (h : Beta (envelope q) p t) :
    (p = [.body] ∧ t = endpoint) ∨
      ∃ p' q', p = .body :: .arg :: p' ∧ Beta q p' q' ∧ t = envelope q' := by
  unfold envelope at h
  cases h with
  | body h =>
    cases h with
    | root => exact .inl ⟨rfl,by simp [endpoint, identSubst]⟩
    | arg h => exact .inr ⟨_,_,rfl,h,rfl⟩
    | fn h =>
      cases h with
      | body h => exact (Final.lam Final.var h).elim

def Bisim (R : Term → Term → Prop) : Prop :=
  ∀ ⦃a b⦄, R a b →
    Shape a b ∧
      (Final a ↔ Final b) ∧
      (Final a → a = b) ∧
      (∀ ⦃p u⦄, Beta a p u →
        ∃ v, Beta b p v ∧ RedexUses a p = RedexUses b p ∧ R u v) ∧
      (∀ ⦃p v⦄, Beta b p v →
        ∃ u, Beta a p u ∧ RedexUses a p = RedexUses b p ∧ R u v)

def Same (a b : Term) : Prop := ∃ R, R a b ∧ Bisim R

end FrontierResearch.Silent
