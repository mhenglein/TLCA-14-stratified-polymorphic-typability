import FrontierResearch.SquarePathRoot

namespace FrontierResearch.SquarePath
open Ty Term Blot Width

/-- Both occurrences see the same free slot. The two original
derivations may use quite different types for the two copies. -/
theorem twice (pos : 1 ≤ n) (a : Typable n (.app x x))
    (move : ∀ {Γ r q}, Reduced n Γ x.shift r q → Clean (.scope 0) Γ →
      Γ[0]? = some bottom → Deriv n Γ u r) : Typable n (.app u u) := by
  obtain ⟨Γ,_,c,d⟩ := a
  have cl : Clean (.scope 0) (bottom :: Γ) := List.forall_mem_cons.mpr ⟨Nat.zero_lt_one,c⟩
  obtain ⟨_,w⟩ := normalize (d.shift c) cl
  have z : (pruneEnv n (bottom :: Γ))[0]? = some bottom := by
    simp [pruneEnv,bottom,prune,live,level,pos,SlotVal,liftSlots]
  obtain ⟨_,_,_,_,core,_⟩ := w.decompose
  rw [shift,ren] at core
  cases core with
  | app f v =>
    have ok := pruneClean (n := n) cl
    exact ⟨_,_,ok,.app (move f ok z) (move v ok z)⟩

theorem Safe.redirect (h : Safe n s) (pos : 2 ≤ n) (e : Redirect.Step n s u) :
    Safe n u := by
  rcases h with d | ⟨f,x,rfl,l,a⟩
  · exact .inl (Redirect.redirect e (by omega) d)
  have r : Thin 0 dup (f.ren Nat.succ) := l.rename (by simp) (by simp)
  unfold Redirect.Step shift at e
  rw [ren] at e
  generalize f.ren Nat.succ = y at e r
  cases e with
  | root le _ _ v => exact (SelfPath.noPut (SelfPath.short r) v (by omega)).elim
  | fn p => obtain ⟨_,_,q⟩ := Blot.site p; exact (normal .dup r q).elim
  | arg p =>
    exact .inr ⟨_,_,rfl,r,twice (by omega) a
      (fun d c z => Redirect.keep p d c z (by omega))⟩

theorem Safe.copy (h : Safe n s) (pos : 2 ≤ n) (e : Prefix.Step n j s u) :
    Safe n u := by
  rcases h with d | ⟨f,x,rfl,l,a⟩
  · exact .inl (Prefix.preserve (by omega) e d)
  have r : Thin 0 dup (f.ren Nat.succ) := l.rename (by simp) (by simp)
  unfold Prefix.Step shift at e
  rw [ren] at e
  generalize f.ren Nat.succ = y at e r
  cases e with
  | root le _ _ v => exact (SelfPath.noTarget (SelfPath.short r) v (by omega)).elim
  | fn p => obtain ⟨_,_,q⟩ := Width.site p; exact (normal .dup r q).elim
  | arg p =>
    exact .inr ⟨_,_,rfl,r,twice (by omega) a
      (fun d c z => Prefix.keep p d c z (by omega))⟩

theorem invariant (pos : 2 ≤ n) (a : Typable n (.app x x)) (p : Path n b (.app dup x) u) :
    Safe n u := by
  induction p with
  | start => exact .inr ⟨_,_,rfl,.refl _,a⟩
  | erase _ e ih => exact ih.erase pos e
  | swap _ e ih => exact ih.swap e
  | redirect _ e ih => exact ih.redirect pos e
  | copy _ _ e ih => exact ih.copy pos e
  | exit _ e ih => exact ih.exit pos e

/-- S may be open and may have arbitrary redexes. -/
theorem topIff (pos : 2 ≤ n) (x : Term) (b : Nat) :
    (∃ s u, Path n b (.app dup x) s ∧ Top s u ∧ ¬ Typable n u) ↔
      ¬ Typable n (.app x x) := by
  constructor
  · rintro ⟨_,_,h,e,no⟩ a
    exact no ((invariant pos a h).top pos e)
  · exact fun no => ⟨_,_,.start,.beta,no⟩

theorem missed (pos : 2 ≤ n) (a : Typable n (.app x x)) :
    ¬ Path n b (.app dup x) (.app dup dup) :=
  fun h => Hide.noLoop n ((invariant pos a h).top pos .beta)

/-- A step strictly inside the argument need not be safe, even if
every top exit passes. This family works with no copy moves at all. -/
theorem internal (pos : 2 ≤ n) (b : Nat) :
    let x := Term.app ident (first (n-1))
    Typable n (.app x x) ∧
      (∀ s u, Path n b (.app dup x) s → Top s u → Typable n u) ∧
      ∃ u, Exit (.app dup x) u ∧ ¬ Typable n u := by
  intro x
  have wrap {a} (d : Deriv n [] (first (n-1)) a) : Deriv n [] x a :=
    .app (.lam (d.closed (by simp [Clean])) (.var rfl)) d
  have q : Typable n (.app x x) :=
    ⟨[],_,by simp [Clean],
      .app (wrap (Hide.padFirst _ (selectorClosed _))) (wrap (projectionType _ _))⟩
  exact ⟨q,fun _ _ h e => (invariant pos q h).top pos e,
    _,.step (.arg .root),(SelfPath.gap pos).1⟩

end FrontierResearch.SquarePath
