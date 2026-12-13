import FrontierResearch.Relay

namespace FrontierResearch.Relay
open Term Switch

def Run (t u : Term) := ∃ j, Steps j t u

theorem Run.refl (t : Term) : Run t t := ⟨0,.nil⟩

theorem Run.one (s : Beta t p u) : Run t u := ⟨1,.cons s .nil⟩

theorem Run.trans (a : Run t u) (b : Run u v) : Run t v := by
  obtain ⟨_,a⟩ := a
  induction a with
  | nil => exact b
  | cons s _ ih =>
    obtain ⟨_,q⟩ := ih b
    exact ⟨_,.cons s q⟩

theorem Run.lam (a : Run t u) : Run (.lam t) (.lam u) := by
  obtain ⟨_,a⟩ := a
  induction a with
  | nil => exact .refl _
  | cons s _ ih =>
    obtain ⟨_,q⟩ := ih
    exact ⟨_,.cons (.body s) q⟩

theorem Run.fn (a : Run t u) : Run (.app t v) (.app u v) := by
  obtain ⟨_,a⟩ := a
  induction a with
  | nil => exact .refl _
  | cons s _ ih =>
    obtain ⟨_,q⟩ := ih
    exact ⟨_,.cons (.fn s) q⟩

theorem Run.arg (a : Run t u) : Run (.app v t) (.app v u) := by
  obtain ⟨_,a⟩ := a
  induction a with
  | nil => exact .refl _
  | cons s _ ih =>
    obtain ⟨_,q⟩ := ih
    exact ⟨_,.cons (.arg s) q⟩

theorem renameStep (s : Beta t p u) (ρ : Nat → Nat) : Beta (t.ren ρ) p (u.ren ρ) := by
  induction s generalizing ρ with
  | @root b a =>
    have h := Beta.root (b := b.ren (liftIndex ρ)) (u := a.ren ρ)
    rw [renSub _ (τ := single a) (π := ρ) (fun j => by cases j <;> rfl)] at h
    exact h
  | body _ ih => exact .body (ih _)
  | fn _ ih => exact .fn (ih _)
  | arg _ ih => exact .arg (ih _)

theorem Run.shifted (a : Run t u) : Run t.shift u.shift := by
  obtain ⟨_,a⟩ := a
  induction a with
  | nil => exact .refl _
  | cons s _ ih =>
    obtain ⟨_,q⟩ := ih
    exact ⟨_,.cons (renameStep s Nat.succ) q⟩

theorem Run.under (t : Term) (h : ∀ j, Run (σ j) (τ j)) :
    Run (t.subst σ) (t.subst τ) := by
  induction t generalizing σ τ with
  | var => exact h _
  | app _ _ l r => exact (l h).fn.trans (r h).arg
  | lam _ ih =>
    apply Run.lam
    apply ih (σ := liftTerms σ) (τ := liftTerms τ)
    intro j
    cases j with
    | zero => exact .refl _
    | succ i => exact (h i).shifted

theorem twice (t : Term) (σ τ : Nat → Term) :
    (t.subst σ).subst τ = t.subst (fun j => (σ j).subst τ) := by
  induction t generalizing σ τ with
  | var => rfl
  | app _ _ l r => rw [subst,subst,subst,l,r]
  | lam _ ih =>
    rw [subst,subst,subst,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      rw [liftTerms,liftTerms,shift,renSub _ (τ := τ) (π := Nat.succ) (fun _ => rfl)]

theorem follow (k i : Nat) (σ : Nat → Term) :
    Run (trail k ((delay i k).subst σ)) (σ i) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    have e : (delay i (k+1)).subst σ = ((delay i k).subst σ).discard := by
      rw [delay,subst,← delayMap i (i+1) k Nat.succ rfl]
      rw [renSub _ (τ := σ) (π := Nat.succ) (fun _ => rfl)]
    rw [e,trail]
    have s := Beta.root (b := ((delay i k).subst σ).shift) (u := ident)
    rw [eraseArgument] at s
    obtain ⟨_,b⟩ := trailStep k s
    exact (Run.one b).trans ih

theorem deliver (k : Nat) (u : Term) : Run (trail k (.app (first k) u)) u := by
  obtain ⟨_,s⟩ := trailStep k (Beta.root (b := delay 0 k) (u := u))
  exact (Run.one s).trans (follow k 0 (single u))

theorem restore (k : Nat) (b : Term) : Run (returned k b) b := by
  have e : b.subst Term.var = b := by
    simpa only [renId] using undoRen b (ρ := id) (σ := Term.var) (fun _ => rfl)
  unfold returned
  conv => rhs; rw [← e]
  apply Run.under
  intro j
  cases j with
  | zero => exact deliver k _
  | succ => exact .refl _

theorem runCopies (k : Nat) (b u : Term) :
    Run ((copies k b u).subst (single (first k))) (b.subst (single u)) := by
  rw [copies,twice]
  apply Run.under
  intro j
  cases j with
  | zero =>
    rw [keep,send,trailSub,subst,eraseArgument]
    exact deliver k u
  | succ => exact .refl _

/-- The new and old redexes have the old ordinary contractum in common. -/
theorem execute (k : Nat) (b u : Term) : Run (pass k b u) (b.subst (single u)) := by
  have erase := Beta.root (b := (copies k b u).shift) (u := .app (.var 0) u.shift)
  rw [eraseArgument] at erase
  refine (Run.one (Beta.fn (u := first k) (.body erase))).trans ?_
  refine (Run.one Beta.root).trans ?_
  exact runCopies k b u

end FrontierResearch.Relay
