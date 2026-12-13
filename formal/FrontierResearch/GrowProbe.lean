import FrontierResearch.GrowLength

namespace FrontierResearch.Grow
open Ty Term Relay

/-- Inspect a call anywhere in the body. The external supplier
crosses every binder on the inspection path by weakening. -/
inductive Observe : Nat → Term → Nat → Term → Term → Prop where
  | here : Head i s j t u → Observe i s j t u
  | fn : Observe i s j t u → Observe i s j (.app t a) u
  | arg : Observe i s j t u → Observe i s j (.app a t) u
  | body : Observe (i+1) s.shift j t u → Observe i s j (.lam t) u

theorem inspect (a : Observe i s j t u) (r : Run u v)
    (w : Reduced n Γ t b q) (c : Clean (.scope 0) Γ) (e : Γ[i]? = some p)
    (d : Deriv n Γ s p) (le : n+j ≤ p.rightLen) : arity v+(j+1) ≤ p.rightLen := by
  induction a generalizing Γ b q with
  | here m =>
    obtain ⟨_,_,_,_,core,_⟩ := w.decompose
    obtain ⟨f,g⟩ := applyHead m e core d le
    exact Nat.le_trans (Nat.add_le_add_right (exposed r f c) _) (Nat.le_of_eq g)
  | fn _ ih =>
    obtain ⟨_,_,_,_,core,_⟩ := w.decompose
    cases core with | app f _ => exact ih r f c e d le
  | arg _ ih =>
    obtain ⟨_,_,_,_,core,_⟩ := w.decompose
    cases core with | app _ x => exact ih r x c e d le
  | body _ ih =>
    obtain ⟨_,_,_,_,core,_⟩ := w.decompose
    cases core with
    | lam ca _ t => exact ih r t (List.forall_mem_cons.mpr ⟨ca,c⟩) e (d.shift c) le

/-- Grow a lower bound from observations on the same original
body. Different observations can use different calls and reductions.
The index j in an observation means that j+1 inputs are supplied. -/
inductive Bound (n : Nat) (s t : Term) : Nat → Prop where
  | start : Run s v → d ≤ arity v → Bound n s t d
  | probe : Bound n s t (n+j) → Observe 0 s.shift j t u → Run u v →
      d ≤ arity v+(j+1) → Bound n s t d

theorem sound (h : Bound n s t d) (body : Reduced n (p :: Γ) t b q)
    (a : Deriv n Γ s p) (c : Clean (.scope 0) Γ) : d ≤ p.rightLen := by
  induction h with
  | start r l => exact Nat.le_trans l (exposed r a c)
  | probe _ obs r l ih =>
    have cg := List.forall_mem_cons.mpr ⟨a.closed c,c⟩
    exact Nat.le_trans l (inspect obs r body cg rfl (a.shift c) ih)

end FrontierResearch.Grow
