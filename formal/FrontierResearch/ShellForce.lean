import FrontierResearch.ShellSpine

namespace FrontierResearch.Shell
open Term

/-- Substitute the head signal at one slot. All other slots and all
arguments can be made arbitrarily long abstractions. -/
def Sees (m i s : Nat) (v t : Term) := ∀ b, ∃ (σ : Nat → Term) (a : Term),
  σ i = v ∧ (∀ j, j ≠ i → b ≤ arity (σ j)) ∧ b ≤ arity a ∧
  Reads m (run (t.subst σ) (List.replicate s a))

theorem lower (ok : Admits (m+2) c r) (p : Sees m i (s+1) v (.lam t)) :
    Sees m (i+1) s v t := by
  intro b
  obtain ⟨σ,a,e,h,l,d⟩ := p b
  let τ := single a
  let ρ := fun j => (liftTerms σ j).subst τ
  have z (j) : ρ (j+1) = σ j := eraseArgument _ _
  refine ⟨ρ,a,(z _).trans e,?_,l,?_⟩
  · intro j ne
    cases j with
    | zero => exact l
    | succ j => rw [z]; exact h j (fun w => ne (congrArg Nat.succ w))
  · rw [List.replicate_succ,subst] at d
    have g := peel ok d
    rwa [Opaque.compose t (ρ := ρ) (fun _ => rfl)] at g

theorem leaf (ok : Admits (m+2) c r) (f : Feed m m v)
    (p : Sees m i s v (run (.var j) xs)) : s = 0 ∧ run (.var j) xs = .var i := by
  obtain ⟨σ,a,e,h,_,d⟩ := p (xs.length+s+1)
  rw [runSub,subst,add] at d
  have eq : j = i := by
    apply Classical.byContradiction
    intro ne
    have x := enough ok d
    rw [List.length_append,List.length_map,List.length_replicate] at x
    have := h j ne
    omega
  subst j
  rw [e] at d
  have w := congrArg List.length (noExtra f d)
  simp only [List.length_append,List.length_map,List.length_replicate,List.length_nil] at w
  cases List.eq_nil_of_length_eq_zero (show xs.length = 0 by omega)
  exact ⟨by omega,rfl⟩

theorem force (ok : Admits (m+2) c r) (f : Feed m m v) (z : Final t)
    (p : Sees m i s v t) : t = delay i s := by
  induction s generalizing i t with
  | zero =>
    obtain ⟨σ,a,_,_,_,d⟩ := p 0
    have q := enough ok d
    rw [List.length_replicate] at q
    have flat : arity t = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (keepsLams _ _) q)
    obtain ⟨j,xs,rfl⟩ := headForm z flat
    exact (leaf ok f p).2
  | succ s ih =>
    by_cases h : arity t = 0
    · obtain ⟨j,xs,rfl⟩ := headForm z h
      exact absurd (leaf ok f p).1 (Nat.succ_ne_zero _)
    cases t with
    | var | app => exact (h rfl).elim
    | lam t =>
      exact congrArg lam (ih (fun _ _ w => z (.body w)) (lower ok p))

/-- In the first probe X ignores its input and returns the signal.
The output must have X at its head, with precisely one argument. -/
theorem operator (ok : Admits (m+2) c r) (f : Feed m m v) (z : Final t)
    (p : ∀ b, ∃ σ : Nat → Term, σ i = v.discard ∧
      (∀ j, j ≠ i → b ≤ arity (σ j)) ∧ Reads m (t.subst σ)) :
    ∃ w, t = .app (.var i) w ∧ Final w := by
  obtain ⟨σ,_,_,h⟩ := p 0
  have u : arity t = 0 := Nat.eq_zero_of_le_zero
    (Nat.le_trans (keepsLams t σ) (Nat.le_of_eq (within h)))
  obtain ⟨j,xs,rfl⟩ := headForm z u
  obtain ⟨τ,e,h,d⟩ := p (xs.length+1)
  rw [runSub,subst] at d
  have eq : j = i := by
    apply Classical.byContradiction
    intro ne
    have x := enough ok d
    rw [List.length_map] at x
    have := h j ne
    omega
  subst j
  rw [e] at d
  cases xs with
  | nil => exact absurd (within d) (Nat.succ_ne_zero _)
  | cons w xs =>
    rw [List.map_cons] at d
    have y := peel ok d
    rw [eraseArgument] at y
    have l := congrArg List.length (noExtra f y)
    simp only [List.length_nil,List.length_map] at l
    cases List.eq_nil_of_length_eq_zero l
    exact ⟨w,rfl,fun _ _ s => z (.arg s)⟩

end FrontierResearch.Shell
