import FrontierResearch.MixedCheckRoot

namespace FrontierResearch.MixedCheck
open Span TailClose MixedPair MixedClose

def potential (c a : Nat) : Nat → Nat
  | 0 | 8 | 11 => a+1+(c+1)
  | 1 | 2 | 5 | 9 | 12 => a+1
  | 4 => a
  | 7 | 10 => a+1+c
  | _ => 0

theorem balances (pos : 2 ≤ n) (w : Active (sample n c a b e) r k) :
    potential c a r.high = potential c a r.low + gap r k := by
  obtain ⟨h,z⟩ := w
  simp [sample,data,triple,pair,MixedPair.call,forest,rules,size] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [gap,potential,Nat.add_assoc]
  all_goals
    have u := roots pos (z rfl) rfl
    simp [root] at u
    omega

theorem quiet (pos : 2 ≤ n) (c a b e) :
    Span.Quiet (graph (sample n c a b e) 13) := by
  intro i d w
  have z : ∀ i j g, graph (sample n c a b e) 13 i j g →
      potential c a i.val = potential c a j.val + g := by
    rintro i j g ⟨r,k,h,t,u,rfl⟩
    rw [t,u]
    exact balances pos h
  have := w.count (h := fun i => potential c a i.val) z
  omega

end FrontierResearch.MixedCheck
