import FrontierResearch.Maximal

namespace FrontierResearch
open Ty Term

/-- Simultaneous term substitution. The atom map allows us to choose a
fresh name at generalization, even when Δ contains additional atoms. -/
theorem Deriv.fill (h : Deriv n Γ t a) (g : Clean (.scope 0) Δ)
    (s : Proper n σ) (f : ∀ i w, Γ[i]? = some w → Deriv n Δ (τ i) (w.sub σ)) :
    Deriv n Δ (t.subst τ) (a.sub σ) := by
  induction h generalizing Δ τ σ with
  | var e => exact f _ _ e
  | @lam a Γ t b ca _ ih =>
    have c := subScope ca s
    refine .lam c (ih (by simp [Clean,c]; exact g) s ?_)
    intro i w e
    cases i with
    | zero =>
      obtain rfl : a = w := Option.some.inj e
      exact .var rfl
    | succ i => exact (f i w e).shift g
  | app _ _ l r => exact .app (l g s f) (r g s f)
  | @gen x Γ t a hx _ ih =>
    obtain ⟨y,v⟩ := pickFresh (a.sub σ :: Δ)
    rw [sub,← subGen (x := x) (i := 0) (v _ List.mem_cons_self)]
    refine .gen (fun b e => v _ (List.mem_cons_of_mem _ e))
      (ih g (s.put (x := x) (u := .atom y) True.intro True.intro) ?_)
    intro i w e
    rw [freshPut (hx w (List.mem_of_getElem? e))]
    exact f i w e
  | inst _ k cl ih =>
    rw [subOpen _ s]
    exact .inst (ih g s f) (by rw [subLevel _ s]; exact k) (subScope cl s)

theorem Deriv.plug (body : Deriv n (a :: Γ) t b) (arg : Deriv n Γ u a)
    (c : Clean (.scope 0) Γ) : Deriv n Γ (t.subst (single u)) b := by
  have f : ∀ i w, (a :: Γ)[i]? = some w → Deriv n Γ (single u i) (w.sub atom) := by
    intro i w e
    rw [subId]
    cases i with
    | zero =>
      obtain rfl : a = w := Option.some.inj e
      exact arg
    | succ i => exact .var e
  simpa only [subId] using body.fill c properAtom f

theorem Reduced.contract (h : Reduced n Γ t a q) (c : Clean (.scope 0) Γ)
    (b : Beta t p u) : Deriv n Γ u a := by
  induction h generalizing p u with
  | var => cases b
  | lam cl _ _ ih =>
    cases b with
    | body e => exact .lam cl (ih (by simp [Clean,cl]; exact c) e)
  | app f x l r =>
    cases b with
    | fn e => exact .app (l c e) x.forget
    | arg e => exact .app f.forget (r c e)
    | root =>
      obtain ⟨_,_,_,_,core,o,g,_⟩ := f.decompose
      cases core with
      | lam _ _ d =>
        cases o
        cases g
        exact d.forget.plug x.forget c
  | gen f _ _ ih => exact .gen f (ih c b)
  | inst _ k cl _ ih => exact .inst (ih c b) k cl

/-- Membership at the same order survives every strong step. -/
theorem Typable.step (h : Typable n t) (b : Beta t p u) : Typable n u := by
  obtain ⟨_,_,c,d⟩ := h
  obtain ⟨_,r⟩ := normalize d c
  exact ⟨_,_,pruneClean c,r.contract (pruneClean c) b⟩

theorem Typable.steps (h : Typable n t) (s : Steps j t u) : Typable n u := by
  induction s with
  | nil => exact h
  | cons e _ ih => exact ih (h.step e)

/-- Include the term itself and subterms under binders, whose external
indices count from their own root. -/
inductive Inside (t : Term) : Term → Prop where
  | here : Inside t t
  | body : Inside t u → Inside t (.lam u)
  | fn : Inside t u → Inside t (.app u v)
  | arg : Inside t u → Inside t (.app v u)

theorem Typable.inside (h : Typable n u) (s : Inside t u) : Typable n t := by
  induction s with
  | here => exact h
  | body _ ih => exact ih h.body
  | fn _ ih => exact ih h.function
  | arg _ ih => exact ih h.argument

/-- The observed call may be created by reduction, buried in an
argument, or about to be erased. A single finite prefix suffices. -/
theorem observedBarrier (s : Steps j t u) (z : Inside (.app (.lam m) (.lam b)) u)
    (e : SelfCall 0 m) (a : ReturnCall 0 k k b) (h : Typable n t) : k+2 ≤ n := by
  by_cases le : k+2 ≤ n
  · exact le
  exfalso
  exact callBarrier e a (monotone (by omega) ((h.steps s).inside z))

end FrontierResearch
