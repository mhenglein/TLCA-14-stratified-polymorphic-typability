import FrontierResearch.Contract

namespace FrontierResearch
open Term

/-- The slot is the head or an entire argument in a left-associated
application. All other subterms are shifted over the missing binder.
The right index is the result of placing u in this single slot. -/
inductive SingleSlot (u : Term) : Term → Term → Prop where
  | head : SingleSlot u (.var 0) u
  | input : SingleSlot u (.app f.shift (.var 0)) (.app f u)
  | push : SingleSlot u b t → SingleSlot u (.app b v.shift) (.app t v)

theorem SingleSlot.substitute (s : SingleSlot u b t) : b.subst (single u) = t := by
  induction s with
  | head => rfl
  | input => rw [subst,eraseArgument]; rfl
  | push _ ih => rw [subst,ih,eraseArgument]

/-- A selected strong step, at any depth and with any pending stack. -/
inductive LinearStep : Term → Term → Prop where
  | root : SingleSlot u b t → LinearStep (.app (.lam b) u) t
  | body : LinearStep t u → LinearStep (.lam t) (.lam u)
  | fn : LinearStep t u → LinearStep (.app t v) (.app u v)
  | arg : LinearStep t u → LinearStep (.app v t) (.app v u)

theorem LinearStep.real (s : LinearStep t u) : ∃ p, Beta t p u := by
  induction s with
  | root e => exact ⟨[],e.substitute ▸ Beta.root⟩
  | body _ ih => obtain ⟨_,e⟩ := ih; exact ⟨_,.body e⟩
  | fn _ ih => obtain ⟨_,e⟩ := ih; exact ⟨_,.fn e⟩
  | arg _ ih => obtain ⟨_,e⟩ := ih; exact ⟨_,.arg e⟩

/-- The result of each internal function position is an arrow. In a
reduced derivation the last rule there cannot be generalization. -/
theorem Reduced.splitSlot (d : Reduced n Γ t a q) (c : Clean (.scope 0) Γ)
    (s : SingleSlot u b t) (e : q = false) :
    ∃ w, Deriv n Γ u w ∧ Deriv n (w :: Γ) b a := by
  induction d generalizing b with
  | var h =>
    cases s with
    | head => exact ⟨_,.var h,.var rfl⟩
  | lam cl m d _ =>
    cases s with
    | head => exact ⟨_,.lam cl d.forget,.var rfl⟩
  | app f x l _ =>
    cases s with
    | head => exact ⟨_,.app f.forget x.forget,.var rfl⟩
    | input => exact ⟨_,x.forget,.app (f.forget.shift c) (.var rfl)⟩
    | push h =>
      have eq : ∀ {r a b t Δ}, Reduced n Δ t (.arr a b) r → r = false := by
        intro r a b t Δ p
        generalize e : Ty.arr a b = w at p
        cases p <;> first | rfl | cases e
      obtain ⟨w,v,z⟩ := l c h (eq f)
      exact ⟨w,v,.app z (x.forget.shift c)⟩
  | gen => cases e
  | inst _ k cl _ ih =>
    obtain ⟨w,v,z⟩ := ih c s rfl
    exact ⟨w,v,.inst z k cl⟩

theorem Reduced.rebuild (d : Reduced n Γ t a false) (c : Clean (.scope 0) Γ)
    (s : SingleSlot u b t) : Deriv n Γ (.app (.lam b) u) a := by
  obtain ⟨w,v,z⟩ := d.splitSlot c s rfl
  exact .app (.lam (v.closed c) z) v

/-- Final generalizations may involve atoms of the selected input.
Put them back outside the reconstructed redex. -/
theorem Reduced.expandLinear (d : Reduced n Γ t a q) (c : Clean (.scope 0) Γ)
    (s : LinearStep r t) : Deriv n Γ r a := by
  induction d generalizing r with
  | var h =>
    cases s with
    | root z => exact (Reduced.var h).rebuild c z
  | lam cl m d l =>
    cases s with
    | root z => exact (Reduced.lam cl m d).rebuild c z
    | body h => exact .lam cl (l (by simp [Clean,cl]; exact c) h)
  | app f x l y =>
    cases s with
    | root z => exact (Reduced.app f x).rebuild c z
    | fn h => exact .app (l c h) x.forget
    | arg h => exact .app f.forget (y c h)
  | gen fresh _ _ ih => exact .gen fresh (ih c s)
  | inst _ k cl _ ih => exact .inst (ih c s) k cl

theorem LinearStep.exactOrder (s : LinearStep t u) (n : Nat) :
    Typable n t ↔ Typable n u := by
  constructor
  · intro h
    obtain ⟨_,e⟩ := s.real
    exact h.step e
  · rintro ⟨_,_,c,d⟩
    obtain ⟨_,z⟩ := normalize d c
    exact ⟨_,_,pruneClean c,z.expandLinear (pruneClean c) s⟩

/-- Even a step that creates the high-cost call inside a surrounding
application can be reversed. Here the projection fills an argument. -/
theorem inputControl (k n : Nat) :
    Typable n (.app (.lam (.app dup (.var 0))) (first k)) ↔ k+2 ≤ n := by
  have p : SingleSlot (first k) (.app dup (.var 0)) (.app dup (first k)) :=
    .input (f := dup)
  exact ((LinearStep.root p).exactOrder n).trans (projectionOrder k n)

/-- The input f arrives with one argument inside and another outside.
Both arguments may use the same free names as f. -/
theorem pendingControl (f u v : Term) (n : Nat) :
    Typable n (.app (.app (.lam (.app (.var 0) u.shift)) f) v) ↔
      Typable n (.app (.app f u) v) :=
  LinearStep.exactOrder (.fn (.root (.push .head))) n

/-- Duplication cannot be admitted. A single root contraction can
lose an arbitrarily large number of orders. -/
theorem duplicationControl (n : Nat) :
    ∃ t u, Beta t [] u ∧ Typable 0 u ∧ ¬ Typable n t := by
  have d := projectionType n 0
  have c : Clean (.scope 0) [] := by simp [Clean]
  have b : ∀ k i Γ, (Γ : List Ty)[i]? = some (selector n) →
      ∃ w, Deriv 0 Γ (delay i k) w := by
    intro k
    induction k with
    | zero => exact fun _ _ e => ⟨_,.var e⟩
    | succ k ih =>
      intro i Γ e
      obtain ⟨_,q⟩ := ih (i+1) (bottom :: Γ) e
      exact ⟨_,.lam (a := bottom) Nat.zero_lt_one q⟩
  obtain ⟨_,q⟩ := b n 0 [selector n] rfl
  exact ⟨.app dup (first n),.app (first n) (first n),.root,
    ⟨[],_,c,.app (.lam (selectorClosed n) q) d⟩,
    fun p => by have := (projectionOrder n n).mp p; omega⟩

end FrontierResearch
