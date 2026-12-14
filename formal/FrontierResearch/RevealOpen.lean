import FrontierResearch.SkipSites

namespace FrontierResearch.Reveal
open Span Skip Term Ty

/-- Replace selected slot occurrences by their supplied projection.
The other occurrences still refer to the original slots. -/
inductive Plug (k : Nat) : Nat → Tree m → Term → Prop where
  | keep : Plug k o t (t.term o)
  | put : Plug k o (.slot i) (first k)
  | fn : Plug k o f x → Plug k o a y → Plug k o (.join f a) (.app x y)
  | under : Plug k (o+1) t u → Plug k o (.later t) (.lam u)

theorem Plug.preserve {h : Fin m → Nat} {t : Tree m} (s : Plug k o t u)
    (g : Given n k o h Γ) (c : Clean (.scope 0) Γ)
    (d : Deriv n Γ (t.term o) b) : Deriv n Γ u b := by
  generalize e : t.term o = v at d
  induction d generalizing t o u with
  | var w =>
    cases s with
    | keep => rw [e]; exact .var w
    | put =>
      rename_i i
      cases e
      obtain ⟨_,v,p,_⟩ := g i
      rw [v] at w
      cases w
      exact p
    | _ => cases e
  | lam cl w ih =>
    cases s with
    | keep => rw [e]; exact .lam cl w
    | under z =>
      cases e
      exact .lam cl (ih z (g.under c _) (List.forall_mem_cons.mpr ⟨cl,c⟩) rfl)
    | _ => cases e
  | app f a x y =>
    cases s with
    | keep => rw [e]; exact .app f a
    | fn p q => cases e; exact .app (x p g c rfl) (y q g c rfl)
    | _ => cases e
  | gen fr _ ih => exact .gen fr (ih s g c e)
  | inst _ le cl ih => exact .inst (ih s g c e) le cl

/-- In addition to copying, allow a partial supply followed by
reductions and selection of a new tree site. -/
inductive Closure (k : Nat) (u : Term) : Tree m → Prop where
  | see {t : Tree m} : Steps j u v → Site t 0 v → Closure k u t
  | reveal {t a : Tree m} : Closure k u t → Plug k 0 t w → Steps j w v → Site a 0 v → Closure k u a
  | copy : Closure k u d → Closure k u t → Change i a a d d → Change i b a t w →
      Closure k u w

theorem Closure.start {t : Tree m} (z : Obtained u t) : Closure k u t := by
  induction z with
  | see s p => exact .see s p
  | copy _ _ a b x y => exact .copy x y a b

theorem add (n Γ i j) : stage n Γ (i+j) = stage n (stage n Γ i) j := by
  induction i generalizing Γ with
  | zero => simp [stage]
  | succ i ih => rw [Nat.succ_add,stage,ih]; rfl

end FrontierResearch.Reveal
