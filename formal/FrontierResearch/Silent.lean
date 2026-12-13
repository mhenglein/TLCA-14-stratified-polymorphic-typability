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

/-- The common second argument of f can be any term, at any stage.
Only the first argument changes from x u to P u to a delayed u. -/
inductive Stage where
  | before (r : Term)
  | middle (r : Term)
  | after (r : Term)

def play (k : Nat) (u : Term) : Stage → Term
  | .before r => q0 k u r
  | .middle r => q1 k u r
  | .after r => q2 k u r

theorem identicalShape (t : Term) : Shape t t := by
  induction t with
  | var => trivial
  | app _ _ l r => exact ⟨l,r⟩
  | lam _ h => exact h

theorem playShape (h : Shape u v) (k : Nat) (i : Stage) :
    Shape (play k u i) (play k v i) := by
  cases i with
  | before r => exact ⟨⟨⟨True.intro,True.intro,h⟩,identicalShape r⟩,identicalShape _⟩
  | middle r => exact ⟨⟨True.intro,identicalShape _,h⟩,identicalShape r⟩
  | after r =>
    have z : Shape (wrap k u) (wrap k v) := by
      induction k with
      | zero => exact h
      | succ _ l => exact l
    exact ⟨⟨True.intro,z⟩,identicalShape r⟩

theorem playedInput (k : Nat) (c : Scoped 0 u) :
    (delay 0 k).subst (single u) = wrap k u :=
  delaySubstInvariant 0 k u (fun _ => c.keepRen (by simp)) _ rfl

theorem playRoot (k : Nat) (r : Term) (c : Scoped 0 u) :
    (qbody u r).subst (single (first k)) = q1 k u (r.subst (single (first k))) := by
  change Term.app (.app (.var 0) (.app (first k) (u.subst (single (first k))))) _ = _
  rw [c.keepSub (by simp)]
  rfl

theorem playStep (i : Stage) (x : Scoped 0 u) (y : Scoped 0 v) (f : Final u)
    (z : Beta (play k u i) p a) :
    ∃ j, a = play k u j ∧ Beta (play k v i) p (play k v j) ∧
      RedexUses (play k u i) p = RedexUses (play k v i) p := by
  cases i with
  | before r =>
    rcases q0Step k f z with ⟨rfl,rfl⟩ | ⟨p',r',rfl,h,rfl⟩
    · refine ⟨.middle (r.subst (single (first k))),playRoot k r x,?_,?_⟩
      · rw [play,play,← playRoot k r y]; exact .root
      · simp only [play,RedexUses,At,q0,qbody,Uses,outsideEmpty x (Nat.zero_le 0),
          outsideEmpty y (Nat.zero_le 0)]
    · exact ⟨.before r',rfl,.fn (.body (.arg h)),rfl⟩
  | middle r =>
    rcases q1Step k f (playedInput k x) z with ⟨p',r',rfl,h,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨.middle r',rfl,.arg h,rfl⟩
    · refine ⟨.after r,rfl,?_,rfl⟩
      rw [play,play,q2,← playedInput k y]
      exact .fn (.arg .root)
  | after r =>
    obtain ⟨p',r',rfl,h,rfl⟩ := q2Step k f z
    exact ⟨.after r',rfl,.arg h,rfl⟩

/-- The same stage persists on the two sides until the inner erasure. -/
def Paired (k : Nat) (u v a b : Term) : Prop :=
  a = b ∨ ∃ i, a = envelope (play k u i) ∧ b = envelope (play k v i)

theorem follows (x : Scoped 0 u) (y : Scoped 0 v) (f : Final u)
    (s : Paired k u v a b) (e : Beta a p t) :
    ∃ w, Beta b p w ∧ RedexUses a p = RedexUses b p ∧ Paired k u v t w := by
  rcases s with rfl | ⟨i,rfl,rfl⟩
  · exact ⟨_,e,rfl,.inl rfl⟩
  rcases envelopeStep e with ⟨rfl,rfl⟩ | ⟨p',q,rfl,h,rfl⟩
  · exact ⟨endpoint,.body .root,rfl,.inl rfl⟩
  obtain ⟨j,rfl,b',d⟩ := playStep i x y f h
  exact ⟨_,.body (.arg b'),d,.inr ⟨j,rfl,rfl⟩⟩

theorem Paired.flip (s : Paired k u v a b) : Paired k v u b a := by
  rcases s with rfl | ⟨i,rfl,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨i,rfl,rfl⟩

theorem pairedBisim (k : Nat) (x : Scoped 0 u) (y : Scoped 0 v) (f : Final u)
    (g : Final v) (sh : Shape u v) : Bisim (Paired k u v) := by
  intro a b s
  refine ⟨?_,?_,?_,fun _ _ e => follows x y f s e,?_⟩
  · rcases s with rfl | ⟨i,rfl,rfl⟩
    · exact identicalShape _
    · exact ⟨True.intro,playShape sh k i⟩
  · rcases s with rfl | ⟨i,rfl,rfl⟩
    · exact Iff.rfl
    · exact ⟨fun h => (h (.body .root)).elim,fun h => (h (.body .root)).elim⟩
  · intro h
    rcases s with rfl | ⟨i,rfl,rfl⟩
    · rfl
    · exact (h (.body .root)).elim
  · intro p w e
    obtain ⟨_,z,l,d⟩ := follows y x g s.flip e
    exact ⟨_,z,l.symm,d.flip⟩

theorem silentPair (k : Nat) (r : Term) : Same (shell k (first k) r) (shell k (wrap k ident) r) :=
  ⟨Paired k (first k) (wrap k ident),.inr ⟨.before r,rfl,rfl⟩,
    pairedBisim k (firstScoped k) (wrappedIdentScoped k)
      (firstFinal k) (wrappedIdentFinal k) (firstWrappedShape k)⟩

/-- Every step label is defined at its reported address, even when
the recorded list of occurrences is empty. -/
theorem seesRedex (s : Beta t p u) :
    ∃ b a, At t p = some (.app (.lam b) a) ∧ RedexUses t p = some (Uses 0 b) := by
  induction s with
  | root => exact ⟨_,_,rfl,rfl⟩
  | body _ h | fn _ h | arg _ h =>
    obtain ⟨b,a,e,w⟩ := h
    exact ⟨b,a,e,w⟩

end FrontierResearch.Silent
