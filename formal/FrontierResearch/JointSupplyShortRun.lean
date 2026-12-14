import FrontierResearch.JointSupplyThreshold
import FrontierResearch.Drop

namespace FrontierResearch.JointSupply.Short
open Term Shell Relay

/-- R₁ ... Rⱼ may be arbitrary terms at the original binding scope.
None may refer to the new parameter. -/
def supply (rs : List Term) : Term := .lam (run (.var 0) (rs.map Term.shift))

/-- Preserve each side obligation once. -/
def retain : List Term → Term → Term
  | [], u => u
  | r::rs, u => .app (retain rs u).discard r

/-- Keep the binder in the indexing of both sides. At the top the
erased receiver must be a shift. Calls can nest, even in a payload. -/
inductive Uses (j : Nat) : Nat → Term → Term → Prop where
  | var : i ≠ k → Uses j i (.var k) (.var k)
  | lam : Uses j (i+1) t u → Uses j i (.lam t) (.lam u)
  | app : Uses j i s v → Uses j i t u → Uses j i (.app s t) (.app v u)
  | call : Uses j i t u → Uses j i (.app (.var i) (hold j t)) u

theorem runRen (f : Term) (rs : List Term) (ρ) :
    (run f rs).ren ρ = run (f.ren ρ) (rs.map (fun r => r.ren ρ)) := by
  induction rs generalizing f with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem shiftRen (u : Term) (ρ) : u.shift.ren (liftIndex ρ) = (u.ren ρ).shift := by
  rw [shift,renComp,renComp]; rfl

theorem supplyRen (rs) (ρ) :
    (supply rs).ren ρ = supply (rs.map (fun t => t.ren ρ)) := by
  simp only [supply,ren,runRen,List.map_map,Function.comp_def,shiftRen]
  rfl

theorem holdSub (j) (t : Term) (σ) : (hold j t).subst σ = hold j (t.subst σ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [hold,Term.discard,subst,shift,renSub _ (τ := σ) (π := Nat.succ) (fun _ => rfl),ih]
    rfl

theorem runFn (r : Run f g) (xs) : Run (run f xs) (run g xs) := by
  induction xs generalizing f g with
  | nil => exact r
  | cons _ _ ih => exact ih r.fn

theorem discardAll (t : Term) (rs : List Term) : Run (run (hold rs.length t) rs) t := by
  induction rs with
  | nil => exact .refl _
  | cons r rs ih =>
    have s := Beta.root (b := (hold rs.length t).shift) (u := r)
    rw [eraseArgument] at s
    exact (runFn (.one s) rs).trans ih

theorem applyAll (t) (rs : List Term) : Run (.app (supply rs) t) (run t rs) := by
  apply (Run.one Beta.root).trans
  rw [runSub,List.map_map]
  have e : (fun u : Term => u.subst (single t)) ∘ Term.shift = id :=
    funext fun u => eraseArgument u _
  rw [e,List.map_id]
  exact .refl _

theorem deliver (t) (rs : List Term) : Run (.app (supply rs) (hold rs.length t)) t :=
  (applyAll _ _).trans (discardAll _ _)

theorem Uses.reduce (h : Uses j i t u) {σ : Nat → Term} {rs : List Term}
    (l : rs.length = j) (e : σ i = supply rs) : Run (t.subst σ) (u.subst σ) := by
  induction h generalizing rs σ with
  | var => exact .refl _
  | lam _ ih =>
    apply Run.lam
    apply ih (rs := rs.map Term.shift) (by simpa using l)
    rw [liftTerms,e,shift,supplyRen]
  | app _ _ left right => exact (left l e).fn.trans (right l e).arg
  | call _ ih =>
    rw [subst,subst,e,holdSub,← l]
    exact (deliver _ _).trans (ih l e)

theorem erase {rs : List Term} (h : Uses rs.length 0 t u.shift) :
    Run (.app (.lam t) (supply rs)) u := by
  have v := h.reduce (σ := single (supply rs)) (rs := rs) rfl rfl
  rw [eraseArgument] at v
  exact (Run.one Beta.root).trans v

theorem retainRun (rs : List Term) (h : Run t u) : Run (retain rs t) (retain rs u) := by
  induction rs with
  | nil => exact h
  | cons _ _ ih => exact ih.shifted.lam.fn

end FrontierResearch.JointSupply.Short
