import FrontierResearch.SquareRun
import FrontierResearch.OpaquePartial
import FrontierResearch.OpaqueReach

namespace FrontierResearch.Opaque
open Term Buried

/-- At least j leading lambdas. -/
def Cover : Nat → Term → Prop
  | 0, _ => True
  | j+1, .lam b => Cover j b
  | _+1, _ => False

theorem twiceCover (i k : Nat) : Cover k (twice i k) := by
  induction k generalizing i with
  | zero => trivial
  | succ _ ih => exact ih _

theorem referenced (h : 0 < uses i t) : i < reach i t := by
  induction t generalizing i with
  | var j =>
    by_cases e : i = j
    · simp [reach,e]
    · simp [uses,e] at h
  | app f a l r =>
    rw [uses] at h
    rw [reach]
    by_cases q : 0 < uses i f
    · exact Nat.lt_of_lt_of_le (l q) (Nat.le_max_left ..)
    · exact Nat.lt_of_lt_of_le (r (by omega)) (Nat.le_max_right ..)
  | lam _ ih => exact Nat.lt_trans (Nat.lt_succ_self _) (ih (i := i+1) h)

theorem distance (p : Cover k t) (h : 0 < uses i t) : i+k < reach i t := by
  induction k generalizing t i with
  | zero => exact referenced h
  | succ k ih =>
    cases t with
    | var | app => cases p
    | lam t =>
      have g := ih (i := i+1) (t := t) p h
      rw [reach]
      omega

theorem unused (t : Term) (c : Scoped d t) (e : d ≤ i) : uses i t = 0 := by
  induction t generalizing d i with
  | var j =>
    have u : j < d := c
    simp [uses,show i ≠ j by omega]
  | app _ _ l r => rw [uses,l c.1 e,r c.2 e]
  | lam _ ih => exact ih c (Nat.succ_le_succ e)

/-- Partial substitution does not change the fully substituted term.
It consumes at least one occurrence, including below nested lambdas. -/
theorem consumes (p : SomeUses i (first k) t u) (h : σ i = first k) :
    u.subst σ = t.subst σ ∧ uses i u < uses i t := by
  induction t generalizing i σ u with
  | var j =>
    cases p
    rw [subst,h,(Silent.firstScoped _).keepSub (by simp),unused _ (Silent.firstScoped k) (Nat.zero_le j)]
    simp [uses]
  | lam t ih =>
    cases p with
    | under r =>
      rw [shift,firstRen] at r
      obtain ⟨f,g⟩ := ih r (σ := liftTerms σ) (by rw [liftTerms,h,shift,firstRen])
      exact ⟨congrArg lam f,g⟩
  | app f a l r =>
    cases p with
    | fn p =>
      obtain ⟨e,k⟩ := l p h
      exact ⟨congrArg (fun z => app z (a.subst σ)) e,Nat.add_lt_add_right k _⟩
    | arg p =>
      obtain ⟨e,k⟩ := r p h
      exact ⟨congrArg (app (f.subst σ)) e,Nat.add_lt_add_left k _⟩
    | both p q =>
      obtain ⟨e,j⟩ := l p h
      obtain ⟨b,v⟩ := r q h
      rw [uses,uses,subst,subst,e,b]
      exact ⟨rfl,Nat.add_lt_add j v⟩

theorem retained (p : Cover k t) (s : SomeUses i v t u) : Cover k u := by
  induction k generalizing i v t u with
  | zero => trivial
  | succ k ih =>
    cases t with
    | var | app => cases p
    | lam t =>
      cases s with
      | under r => exact ih (t := t) p r

/-- Undo a substitution if its target does not occur. -/
theorem restore (t : Term) (e : uses i t = 0)
    (h : ∀ j, j ≠ i → (σ j).ren ρ = .var j) : (t.subst σ).ren ρ = t := by
  induction t generalizing i ρ σ with
  | var j =>
    apply h
    intro u
    simp [uses,u] at e
  | app f a l r =>
    simp only [uses,Nat.add_eq_zero_iff] at e
    rw [subst,ren,l e.1 h,r e.2 h]
  | lam t ih =>
    rw [subst,ren]
    congr 1
    apply ih (i := i+1) e
    intro j ne
    cases j with
    | zero => rfl
    | succ j =>
      have q := h j (fun f => ne (congrArg Nat.succ f))
      rw [liftTerms,Square.throughRen,q]
      rfl

theorem vacuous (e : uses 0 t = 0) (h : Typable n (t.subst (single (first k)))) :
    Typable n (.app (.lam t) (first k)) := by
  have q : (t.subst (single (first k))).shift = t := by
    apply restore _ e
    intro j ne
    cases j with
    | zero => exact (ne rfl).elim
    | succ => rfl
  obtain ⟨Γ,a,c,d⟩ := h
  have f := d.shift (b := inner k) c
  rw [q] at f
  exact ⟨_,_,c,.app (.lam (innerClosed k) f) (small k)⟩

end FrontierResearch.Opaque
