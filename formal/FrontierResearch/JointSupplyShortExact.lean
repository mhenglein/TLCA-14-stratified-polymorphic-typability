import FrontierResearch.JointSupplyShortArrow

namespace FrontierResearch.JointSupply.Short
open Term Ty Only Relay

/-- Type-preserving insertion of all first calls, relative to the
function type at index i, including under intervening binders. -/
def Insert (n : Nat) (y : Ty) (i : Nat) (u t : Term) :=
  ∀ ⦃Γ a⦄, Clean (.scope 0) Γ → Γ[i]? = some y → Deriv n Γ u a → Deriv n Γ t a

theorem Insert.app (h : Insert n y i v s) (k : Insert n y i u t) :
    Insert n y i (.app v u) (.app s t) := by
  intro Γ a c e d
  generalize eq : Term.app v u = r at d
  induction d with
  | var | lam => cases eq
  | app w z => cases eq; exact .app (h c e w) (k c e z)
  | gen f _ ih => exact .gen f (ih c e eq)
  | inst _ l u ih => exact .inst (ih c e eq) l u

theorem Insert.lam (h : Insert n y (i+1) u t) : Insert n y i (.lam u) (.lam t) := by
  intro Γ a c e d
  generalize eq : Term.lam u = r at d
  induction d with
  | var | app => cases eq
  | lam cl b => cases eq; exact .lam cl (h (List.forall_mem_cons.mpr ⟨cl,c⟩) e b)
  | gen f _ ih => exact .gen f (ih c e eq)
  | inst _ l u ih => exact .inst (ih c e eq) l u

theorem Uses.insert (h : Uses j i t u) (l : j+2 ≤ n)
    (len : ds.length = j) (v : Clean (.scope 0) ds) (f : Clean (.fresh x) ds) :
    Insert n (general ds x) i u t := by
  induction h with
  | var => intro _ _ _ _ d; exact d
  | lam _ ih => exact ih.lam
  | app _ _ a b => exact a.app b
  | call _ ih =>
    intro Γ a c e d
    have y := instantiate (n := n) (by omega) v f (.var e) (d.closed c)
    have z := delayInput v c (ih c e d)
    rw [len] at z
    exact .app y z

theorem backward {rs : List Term} (h : Uses rs.length 0 t u.shift)
    (l : rs.length+2 ≤ n) : Converts n (retain rs u) (.app (.lam t) (supply rs)) := by
  intro Γ a q d c
  obtain ⟨ds,p,v⟩ := readRetained rs d
  obtain ⟨x,z⟩ := pickFresh (ds++Γ)
  obtain ⟨f,g⟩ : Clean (.fresh x) ds ∧ Clean (.fresh x) Γ := by
    simpa [Clean,or_imp,forall_and] using z
  have y := p.supplier c g
  have cl := y.closed c
  have m := h.insert l p.length (p.closed c) f (List.forall_mem_cons.mpr ⟨cl,c⟩)
    rfl (v.shift c)
  exact ⟨_,.app (.lam cl m) y,.refl _⟩

/-- The receiver and payloads obey Uses, including any nested first
calls. The one-hole context is arbitrary. All j side arguments are
retained even when there are no calls. -/
theorem contextual {rs : List Term} (h : Uses rs.length 0 t u.shift)
    (l : rs.length+2 ≤ n) :
    SameAt n (.app (.lam t) (supply rs)) (retain rs u) :=
  fun c => ⟨(forward h).use c,(backward h l).use c⟩

theorem machine {rs : List Term} (h : Uses rs.length 0 t u.shift)
    (l : rs.length+2 ≤ n) (c : Context) :
    Contact.Local.decideTerm n (c.fill (.app (.lam t) (supply rs))) =
    Contact.Local.decideTerm n (c.fill (retain rs u)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Contact.Local.exactDecision (by omega),Contact.Local.exactDecision (by omega)]
  exact contextual h l c

end FrontierResearch.JointSupply.Short
