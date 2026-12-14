import FrontierResearch.JointSupplySyntax

namespace FrontierResearch.JointSupply
open Term Ty MixedLower

theorem tallOf (g : Valid n b) (h : Present b) : n ≤ b.height := by
  obtain ⟨d,k,w⟩ := h
  obtain ⟨_,_⟩ := g.room d k w
  omega

theorem after (c : Closed a) (t : Trim n a) (h : n ≤ a.rightLen)
    (o : Opens n a r j) (g : Closes n Γ r b k) :
    Link n (witness n a) (witness n b) := by
  induction o with
  | nil =>
    induction g with
    | nil => exact Link.refl _ _
    | step _ l u ih =>
      have x := u.keep c t
      exact ih.trans (close x.1 ⟨of_decide_eq_true l,x.2.1.close⟩)
  | @step u b _ _ _ cu tu _ ih =>
    have y := opening c t h cu tu
    exact y.trans (ih (scopeOpen c cu) (t.2.openAt cu tu)
      (Nat.le_trans h (lenOpen b)) g)

theorem lookup (c : Clean (.scope 0) Γ) (g : TrimEnv n Γ)
    (e : Γ[i]? = some a) (h : Present (witness n a))
    (w : Reduced n Γ (.var i) b q) : Link n (witness n a) (witness n b) := by
  obtain ⟨_,_,_,_,f,o,v,_⟩ := w.decompose
  cases f with
  | var p =>
    rw [e] at p
    cases p
    have m := List.mem_of_getElem? e
    exact after (c _ m) (g _ m) (tallOf (valid (g _ m)) h) o v

/-- A term can stand for a shared value if each of its typings gives
a comparison out of the same row. This allows actual calls as leaves. -/
def Sources (n : Nat) (Γ : List Ty) (s : Fin m → Term) (a : Fin m → Series) :=
  ∀ i ⦃b q⦄, Reduced n Γ (s i) b q → Link n (a i) (witness n b)

theorem Sources.extend (w : Sources n Γ s a) (c : Clean (.scope 0) Γ)
    (g : TrimEnv n Γ) (cl : Closed x) (tr : Trim n x) (h : Present (witness n x)) :
    Sources n (x::Γ) (under s) (push (witness n x) a) := by
  intro i b q r
  cases i using Fin.cases with
  | zero =>
    exact lookup (List.forall_mem_cons.mpr ⟨cl,c⟩)
      (List.forall_mem_cons.mpr ⟨tr,g⟩) (i := 0) rfl h r
  | succ i =>
    simp only [under,pushSucc] at r ⊢
    exact w i (Overlap.remove r)

theorem extract {s : Fin m → Term} {a : Fin m → Series} {t : Expr m}
    (h : ∀ i, Present (a i)) (u : Sources n Γ s a)
    (c : Clean (.scope 0) Γ) (g : TrimEnv n Γ) (v : Reduced n Γ (t.term s) b q) :
    Read n a t (witness n b) := by
  induction t generalizing Γ b q with
  | slot i => exact .slot (valid (v.trim g)) (u i v)
  | later t ih =>
    obtain ⟨_,_,_,_,f,o,z,_⟩ := v.decompose
    have cl := f.reduced.forget.closed c
    have tr := f.reduced.trim g
    cases f with
    | lam _ _ w =>
      have r := ih h u c g (Overlap.remove w)
      have k := Read.later (valid tr) r (by rw [arrow cl tr]; exact Link.refl _ _)
      exact k.change (after cl tr (k.tall h) o z) (valid (v.trim g))
  | join f t ihf iht =>
    obtain ⟨_,_,_,_,w,o,z,_⟩ := v.decompose
    have cl := w.reduced.forget.closed c
    have tr := w.reduced.trim g
    cases w with
    | app d p =>
      have l := ihf h u c g d
      have r := iht h u c g p
      have k := Read.join (valid tr) l r (by
        rw [arrow (d.forget.closed c) (d.trim g)]; exact Link.refl _ _)
        (MixedLower.call (d.trim g) (r.tall h))
      exact k.change (after cl tr (k.tall h) o z) (valid (v.trim g))
  | bind arg t iha ihb =>
    obtain ⟨_,_,_,_,w,o,z,_⟩ := v.decompose
    have cl := w.reduced.forget.closed c
    have tr := w.reduced.trim g
    cases w with
    | app d p =>
      obtain ⟨_,body⟩ := Relay.bodyAt d
      have r := iha h u c g p
      have cx := p.forget.closed c
      have tx := p.trim g
      have hp := r.present h
      have l := ihb (pushAll hp h) (u.extend c g cx tx hp)
        (List.forall_mem_cons.mpr ⟨cx,c⟩) (List.forall_mem_cons.mpr ⟨tx,g⟩) body
      exact .bind (valid (v.trim g)) r l (after cl tr (l.tall (pushAll hp h)) o z)

end FrontierResearch.JointSupply
