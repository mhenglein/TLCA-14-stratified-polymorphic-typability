import FrontierResearch.SkipChange

namespace FrontierResearch.Skip
open Span Term Ty

/-- Keep earlier observations. A later copy can use the result of
a previous one on either side. No reduction strategy is fixed. -/
inductive Obtained (u : Term) : Tree m → Prop where
  | see : Steps j u v → Site t 0 v → Obtained u t
  | copy : Obtained u d → Obtained u t → Change i a a d d → Change i b a t w →
      Obtained u w

theorem listed {t : Tree m} {ts : List (Tree m)} (e : t ∈ ts) :
    Obtained (.lam (collect ts)) t := .see .nil (.under (site e))

theorem found {t : Tree m} (d : Deriv n Γ u b) (v : Site t o u) :
    ∃ a, Deriv n Γ (t.term o) a := by
  induction d generalizing o with
  | gen _ _ ih | inst _ _ _ ih => exact ih v
  | var e =>
    cases v with
    | here z => exact ⟨_,z ▸ Deriv.var e⟩
  | lam cl w ih =>
    cases v with
    | here z => exact ⟨_,z ▸ Deriv.lam cl w⟩
    | under p =>
      obtain ⟨_,f⟩ := ih p
      exact ⟨_,drop f⟩
  | app x y a b =>
    cases v with
    | here z => exact ⟨_,z ▸ Deriv.app x y⟩
    | fn p => exact a p
    | arg p => exact b p

/-- Different observations may have spent different numbers of
beta steps. Extra pruning aligns their contexts without further steps. -/
def stage (n : Nat) (Γ : List Ty) : Nat → List Ty
  | 0 => Γ
  | j+1 => stage n (pruneEnv n Γ) j

theorem inputs {h : Fin m → Nat} (g : Given n k o h Γ) (c : Clean (.scope 0) Γ) (j) :
    Given n k o h (stage n Γ j) ∧ Clean (.scope 0) (stage n Γ j) := by
  induction j generalizing Γ with
  | zero => exact ⟨g,c⟩
  | succ j ih => exact ih (g.pruned c) (pruneClean c)

theorem pad (d : Deriv n Γ u b) (c : Clean (.scope 0) Γ) (j) :
    ∃ a, Deriv n (stage n Γ j) u a := by
  induction j generalizing Γ b with
  | zero => exact ⟨_,d⟩
  | succ j ih =>
    obtain ⟨_,w⟩ := normalize d c
    exact ih w.forget (pruneClean c)

theorem observeAt {t : Tree m} (d : Deriv n Γ u b) (c : Clean (.scope 0) Γ)
    (s : Steps j u v) (p : Site t 0 v) (e : j ≤ r) :
    ∃ a, Deriv n (stage n Γ r) (t.term 0) a := by
  induction s generalizing Γ b r with
  | nil =>
    obtain ⟨_,w⟩ := found d p
    exact pad w c r
  | cons step _ ih =>
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨_,w⟩ := normalize d c
      rw [stage]
      exact ih (Γ := pruneEnv n Γ) (w.contract (pruneClean c) step) (pruneClean c) p (by omega)

theorem Obtained.common {t : Tree m} {h : Fin m → Nat} (z : Obtained u t)
    (l : n ≤ k+1) (g : Given n k 0 h Γ) (c : Clean (.scope 0) Γ) (d : Deriv n Γ u b) :
    ∃ j, ∀ r ≥ j, ∃ a, Deriv n (stage n Γ r) (t.term 0) a := by
  induction z with
  | see s p => exact ⟨_,fun _ e => observeAt d c s p e⟩
  | @copy _ _ _ i _ _ _ _ _ donor target a b =>
    obtain ⟨j,a⟩ := a g
    obtain ⟨p,b⟩ := b g
    refine ⟨max j p,?_⟩
    intro r e
    obtain ⟨_,x⟩ := a r (by omega)
    obtain ⟨_,y⟩ := b r (by omega)
    obtain ⟨f,w⟩ := inputs g c r
    obtain ⟨_,v,q,_⟩ := f i
    have z := (firstLocked q w l).2
    exact ⟨_,(target.route w y v z).2 (donor.route w x v z).1⟩

end FrontierResearch.Skip
