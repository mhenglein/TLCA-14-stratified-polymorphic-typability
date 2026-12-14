import FrontierResearch.OpaqueRules

namespace FrontierResearch.Opaque
open Term

/-- Accessibility is oriented towards successors, with no branching bound. -/
def Stops (copy : Bool) (r : Rule → Prop) (t : Term) : Prop :=
  Acc (fun u v => Step copy r v u) t

/-- Assumptions weaker than an exact normalization criterion.
The first rules out false negatives. The second preserves membership. -/
structure Admits (n : Nat) (copy : Bool) (r : Rule → Prop) : Prop where
  stops : ∀ {t}, Typable n t → Stops copy r t
  forward : ∀ {t u}, Typable n t → Step copy r t u → Typable n u

def HasApp : Term → Prop
  | .app _ _ => True
  | .lam t => HasApp t
  | .var _ => False

theorem hasImage (e : HasApp t) (σ : Nat → Term) : HasApp (t.subst σ) := by
  induction t generalizing σ with
  | var => cases e
  | app => trivial
  | lam _ ih => exact ih e _

def change (σ : Nat → Term) (i : Nat) (f : Term) := fun j => if j = i then f else σ j

/-- If a rule with two distinct variable operands produces an application,
it can be repeated forever at an application in its own output. -/
theorem again (copy : Bool) (h : r ⟨.var i,.var j,y⟩) (d : i ≠ j) (v : HasApp y)
    (a : HasApp t) : ∃ u, Step copy r t u ∧ HasApp u := by
  induction t with
  | var => cases a
  | lam t ih =>
    obtain ⟨u,p,q⟩ := ih a
    exact ⟨_,.under p,q⟩
  | app f b =>
    let σ := fun k => if k = i then f else b
    have p := Step.applyRule (copy := copy) h σ
    rw [subst,subst,show σ i = f by simp [σ],show σ j = b by simp [σ,Ne.symm d]] at p
    exact ⟨_,p,hasImage v σ⟩

theorem flat (h : r ⟨.var i,.var j,y⟩) (d : i ≠ j) (s : Stops copy r t)
    (a : HasApp t) : ¬ HasApp y := by
  intro v
  induction s with
  | intro t _ ih =>
    obtain ⟨u,p,q⟩ := again copy h d v a
    exact ih u p q

/-- Without an application there is just one leaf. One of two changes
at distinct slots must leave the whole result alone. -/
theorem oneLeaf (e : ¬ HasApp t) (c : ∀ i, σ i = τ i ∨ σ i = ρ i) :
    t.subst σ = t.subst τ ∨ t.subst σ = t.subst ρ := by
  induction t generalizing σ τ ρ with
  | var => exact c _
  | app => exact (e trivial).elim
  | lam t ih =>
    apply Or.imp (congrArg lam) (congrArg lam)
    apply ih e
    intro j
    cases j with
    | zero => exact .inl rfl
    | succ j => exact (c j).imp (congrArg shift) (congrArg shift)

theorem giveVariable (pos : 1 ≤ n) (h : Typable n (.lam t)) :
    Typable n (.app (.lam t) (.var 0)) := by
  obtain ⟨Γ,b,c,d⟩ := h.body
  have p := d.free c pos (Nat.le_add_right Γ.length 2)
  rw [leavesEnv,List.replicate_succ,List.replicate_succ] at p
  exact ⟨_,_,leavesClean (Γ.length+1),.app (.lam (a := bottom) Nat.zero_lt_one p)
    (.var (by simp [leavesEnv,List.replicate_succ]))⟩

theorem generic (ok : Admits n copy r) (pos : 1 ≤ n) (h : r ⟨.var i,.var j,y⟩)
    (d : i ≠ j) (f : σ i = .lam b) (l : Typable n (σ i)) (a : Typable n (σ j)) :
    Typable n (y.subst σ) := by
  let τ := change σ i (.var 0)
  let ρ := change σ j (.var 0)
  have left : Typable n (.app (τ i) (τ j)) := by
    simp only [τ,change,if_neg (Ne.symm d)]
    exact (freeCall pos _).mpr a
  have right : Typable n (.app (ρ i) (ρ j)) := by
    simp only [ρ,change,if_neg d,f]
    rw [f] at l
    exact giveVariable pos l
  have e := flat h d (ok.stops left) trivial
  have c (k : Nat) : σ k = τ k ∨ σ k = ρ k := by
    by_cases z : k = i
    · exact .inr (by simp [ρ,change,z,d])
    · exact .inl (by simp [τ,change,z])
  rcases oneLeaf e c with g | g
  · rw [g]; exact ok.forward left (.applyRule h τ)
  · rw [g]; exact ok.forward right (.applyRule h ρ)

end FrontierResearch.Opaque
