import FrontierResearch.DistributeType

namespace FrontierResearch.Distribute
open Term Ty

/-- Replace every call of binder i. Its arguments may themselves
contain calls, and the selected binder may sit under other lambdas. -/
inductive ReplaceCalls (f g : Nat → Term) : Nat → Term → Term → Prop where
  | var : j ≠ i → ReplaceCalls f g i (.var j) (.var j)
  | lam : ReplaceCalls f g (i+1) t u → ReplaceCalls f g i (.lam t) (.lam u)
  | app : ReplaceCalls f g i t u → ReplaceCalls f g i v w →
      ReplaceCalls f g i (.app t v) (.app u w)
  | call : ReplaceCalls f g i t u → ReplaceCalls f g i (.app (f i) t) (.app (g i) u)

theorem ReplaceCalls.flip (p : ReplaceCalls f g i t u) : ReplaceCalls g f i u t := by
  induction p with
  | var e => exact .var e
  | lam _ l => exact .lam l
  | app _ _ l r => exact .app l r
  | call _ l => exact .call l

structure Change (i : Nat) (a b : Ty) (Γ Δ : List Ty) : Prop where
  old : Γ[i]? = some a
  new : Δ[i]? = some b
  other : ∀ j, j ≠ i → ∀ t, Γ[j]? = some t → Δ[j]? = some t
  fresh : ∀ x, Clean (.fresh x) Γ → Clean (.fresh x) Δ

theorem Change.here (h : ∀ x, a.ok (.fresh x) → b.ok (.fresh x)) :
    Change 0 a b (a :: Γ) (b :: Γ) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro j ne t e
    cases j with
    | zero => exact (ne rfl).elim
    | succ => exact e
  · intro x c v m
    rcases List.mem_cons.mp m with rfl | m
    · exact h x (c _ List.mem_cons_self)
    · exact c v (List.mem_cons_of_mem _ m)

theorem Change.under (h : Change i a b Γ Δ) : Change (i+1) a b (v :: Γ) (v :: Δ) := by
  refine ⟨h.old,h.new,?_,?_⟩
  · intro j ne t e
    cases j with
    | zero => exact e
    | succ j => exact h.other j (fun u => ne (congrArg Nat.succ u)) _ e
  · intro x c t m
    rcases List.mem_cons.mp m with rfl | m
    · exact c _ List.mem_cons_self
    · exact h.fresh x (fun _ e => c _ (List.mem_cons_of_mem _ e)) t m

def AtCall (n : Nat) (a b : Ty) (f g : Nat → Term) :=
  ∀ ⦃i Γ Δ x y q u⦄, Change i a b Γ Δ → Clean (.scope 0) Δ →
    Reduced n Γ (f i) (.arr x y) q → Deriv n Δ u x → Deriv n Δ (.app (g i) u) y

theorem replace (rule : AtCall n a b f g) (d : Reduced n Γ t r q)
    (atSite : ReplaceCalls f g i t u) (h : Change i a b Γ Δ) (c : Clean (.scope 0) Δ) :
    Deriv n Δ u r := by
  induction d generalizing i Δ u with
  | var e =>
    cases atSite with | var ne => exact .var (h.other _ ne _ e)
  | lam v _ _ ih =>
    cases atSite with
    | lam t => exact .lam v (ih t h.under (by simp [Clean,v]; exact c))
  | app p _ l r =>
    cases atSite with
    | app s t => exact .app (l s h c) (r t h c)
    | call s => exact rule h c p (r s h c)
  | gen e _ _ ih => exact .gen (h.fresh _ e) (ih atSite h c)
  | inst _ l v _ ih => exact .inst (ih atSite h c) l v

def delayed (i : Nat) := (Term.var i).discard

theorem delayHead (e : DropDomain a b) : AtCall n a b Term.var delayed := by
  intro i Γ Δ x y q u h c p v
  obtain ⟨_,r⟩ := Redirect.lookupArrow p h.old
  have d := e.consume r (Deriv.var h.new)
  exact .app (.lam (v.closed c) (d.shift c)) v

theorem useResult (p : Deriv n Γ (.var i) r) (h : Change i a b Γ Δ)
    (v : Deriv n Δ u a) : Deriv n Δ u r := by
  generalize eq : Term.var i = z at p
  induction p with
  | var m =>
    cases eq
    rw [h.old] at m
    cases m
    exact v
  | lam | app => cases eq
  | gen f _ ih => exact .gen (h.fresh _ f) (ih h eq)
  | inst _ l c ih => exact .inst (ih h eq) l c

theorem resumeHead (pos : 2 ≤ n) (ca : Closed a) :
    AtCall n a (waitFor 1 a) delayed Term.var := by
  intro i Γ Δ x y q u h c p v
  obtain ⟨_,_,_,_,core,o,g,_⟩ := p.decompose
  cases core with
  | lam _ _ d =>
    cases o
    cases g
    have r := restrict (t := .var i) (ρ := Nat.succ) (Δ := Γ) d.forget
      (fun _ _ e => e) (fun _ m => List.mem_cons_of_mem _ m)
    exact useResult r h (.app (skipCall (.var h.new) pos ca (v.closed c)) v)

end FrontierResearch.Distribute
