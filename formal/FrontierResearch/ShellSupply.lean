import FrontierResearch.ShellForce
import FrontierResearch.RedirectSharp

namespace FrontierResearch.Shell
open Term Opaque

/-- Add unused parameters without capturing the value. -/
def hold : Nat → Term → Term
  | 0, v => v
  | s+1, v => (hold s v).discard

theorem held (i s : Nat) (σ : Nat → Term) :
    (delay i s).subst σ = hold s (σ i) := by
  induction s with
  | zero => rfl
  | succ _ ih => rw [Column.delayEq,ih,hold]

def arrows (a : Ty) : Nat → Ty → Ty
  | 0, b => b
  | s+1, b => .arr a (arrows a s b)

theorem typeHold (s) (u : Deriv n Γ v b) (c : Clean (.scope 0) Γ) (e : Closed a) :
    Deriv n Γ (hold s v) (arrows a s b) := by
  induction s with
  | zero => exact u
  | succ s ih => exact .lam e (ih.shift c)

theorem typeRun (s) (p : Deriv n Γ x (arrows a s b)) (q : Deriv n Γ w a) :
    Deriv n Γ (run x (List.replicate s w)) b := by
  induction s generalizing x with
  | zero => exact p
  | succ s ih =>
    rw [List.replicate_succ]
    exact ih (.app p q)

theorem typeFirst (s) (a : Ty) (ca : Closed a) (cb : Closed b) :
    Deriv n Γ (first s) (.arr b (arrows a s b)) := by
  suffices ∀ i Γ, Γ[i]? = some b → Deriv n Γ (delay i s) (arrows a s b) from
    .lam cb (this 0 _ rfl)
  induction s with
  | zero => exact fun _ _ e => .var e
  | succ _ ih => exact fun i _ h => .lam ca (ih (i+1) _ h)

theorem lone (z : Offers m v) (s b : Nat) :
    Reads m (run (hold s v) (List.replicate s (first b))) := by
  obtain ⟨Γ,c,p,h⟩ := z
  exact h _ (typeRun s (typeHold s p c (innerClosed b)) (small b))

theorem ignore (z : Offers m v) (s b : Nat) :
    Reads m (.app v.discard (hold s (first b))) := by
  obtain ⟨Γ,c,p,h⟩ := z
  have d := typeHold s (small (Γ := Γ) (n := m+2) b) c (innerClosed b)
  exact h _ (.app (.lam (d.closed c) (p.shift c)) d)

theorem choose (z : Offers m v) (s b : Nat) :
    Reads m (run (.app (first b) (hold s v))
      (List.replicate b (first b) ++ List.replicate s (first b))) := by
  obtain ⟨Γ,c,p,h⟩ := z
  have d := typeHold s p c (innerClosed b)
  rw [← add]
  exact h _ (typeRun s (typeRun b (.app (typeFirst b _ (innerClosed b) (d.closed c)) d)
    (small b)) (small b))

theorem dropHeld (ok : Admits (m+2) c r)
    (h : Reads m (run (hold b t) (List.replicate b w ++ xs))) : Reads m (run t xs) := by
  induction b with
  | zero => exact h
  | succ b ih =>
    rw [hold,List.replicate_succ,List.cons_append] at h
    have e := peel ok h
    rw [eraseArgument] at e
    exact ih e

theorem takeArg (ok : Admits (m+2) c r)
    (h : Reads m (run (.app (first b) t) (List.replicate b w ++ xs))) :
    Reads m (run t xs) := by
  have p := preserve ok h (along (Step.beta (Beta.root (b := delay 0 b) (u := t))) (List.replicate b w ++ xs))
  rw [held] at p
  exact dropHeld ok p

end FrontierResearch.Shell
