import FrontierResearch.RedirectStep
import FrontierResearch.Drop

namespace FrontierResearch.Distribute
open Term Ty

/-- Removing an unused term parameter drops one domain under the
leading quantifiers. Keep those quantifiers, including vacuous ones. -/
inductive DropDomain : Ty → Ty → Prop where
  | arrow : DropDomain (.arr a b) b
  | all : DropDomain a b → DropDomain (.all a) (.all b)

theorem DropDomain.guard (e : DropDomain a b) (h : a.ok g) : b.ok g := by
  induction e generalizing g with
  | arrow => exact h.2
  | all _ ih => exact ih h

theorem DropDomain.lower (e : DropDomain a b) : b.level d ≤ a.level d := by
  induction e generalizing d with
  | arrow => simp only [level,forkCost]; split <;> omega
  | all _ ih => exact ih

theorem DropDomain.close (e : DropDomain a b) :
    DropDomain (a.close x d) (b.close x d) := by
  induction e generalizing d with
  | arrow => exact .arrow
  | all _ ih => exact .all ih

theorem DropDomain.opened (e : DropDomain a b) :
    DropDomain (openAt u d a) (openAt u d b) := by
  induction e generalizing d with
  | arrow => exact .arrow
  | all _ ih => exact .all ih

/-- The dropped type can cost less at a prefix opening, never more. -/
theorem DropDomain.consume (h : Opens n a (.arr v w) j)
    (e : DropDomain a b) (d : Deriv n Γ s b) : Deriv n Γ s w := by
  generalize eq : Ty.arr v w = r at h
  induction h generalizing b with
  | nil =>
    cases eq
    cases e
    exact d
  | step c u _ _ ih =>
    cases e with
    | all q => exact ih q.opened (.inst d (Nat.le_trans q.lower c) u) eq

/-- Strip unused assumptions by reading the renaming backwards. -/
theorem restrict (h : Deriv n Γ (t.ren ρ) a)
    (back : ∀ i b, Γ[ρ i]? = some b → Δ[i]? = some b)
    (sub : ∀ b ∈ Δ, b ∈ Γ) : Deriv n Δ t a := by
  generalize eq : t.ren ρ = s at h
  induction h generalizing Δ t ρ with
  | var e =>
    cases t <;> cases eq
    exact .var (back _ _ e)
  | lam c _ ih =>
    cases t <;> cases eq
    refine .lam c (ih (ρ := liftIndex ρ) ?_ ?_ rfl)
    · intro i b e
      cases i with
      | zero => exact e
      | succ i => exact back i b e
    · intro b v
      exact List.mem_cons.mpr ((List.mem_cons.mp v).imp_right (sub _))
  | app _ _ l r =>
    cases t <;> cases eq
    exact .app (l back sub rfl) (r back sub rfl)
  | gen f _ ih => exact .gen (fun b m => f b (sub b m)) (ih back sub eq)
  | inst _ c u ih => exact .inst (ih back sub eq) c u

theorem strip (h : Reduced n Γ t.discard a q) :
    ∃ b, DropDomain a b ∧ Deriv n Γ t b := by
  obtain ⟨_,_,_,_,k,o,g,last⟩ := h.decompose
  cases k with
  | lam c _ body =>
    cases o
    have start := restrict (t := t) (ρ := Nat.succ) (Δ := Γ) body.forget
      (fun _ _ e => e) (fun _ m => List.mem_cons_of_mem _ m)
    clear h last
    induction g with
    | nil => exact ⟨_,.arrow,start⟩
    | step f _ _ ih =>
      obtain ⟨_,e,d⟩ := ih
      exact ⟨_,e.close.all,.gen f d⟩

end FrontierResearch.Distribute
