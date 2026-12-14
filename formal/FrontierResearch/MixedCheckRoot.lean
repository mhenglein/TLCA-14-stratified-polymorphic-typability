import FrontierResearch.MixedCloseExact

namespace FrontierResearch.MixedCheck
open Span TailClose MixedPair MixedClose

def sample (n c a b e : Nat) := data n (row c a b e) triple

def root (c a i j : Nat) : Prop :=
  ((i=0 ∨ i=8 ∨ i=11) → j=c) ∧ ((i=1 ∨ i=5) → j=a)

theorem roots (pos : 2 ≤ n) (h : Mark (sample n c a b e) i d j)
    (z : d = 0) : root c a i j := by
  induction h with
  | @seed i u =>
    change i < 4 at u
    change root c a i (row c a b e i)
    constructor
    · intro f
      rw [show i=0 by omega]
      rfl
    · intro f
      rw [show i=1 by omega]
      rfl
  | up h _ _ _ _ _ ih =>
    simp [sample,data,triple,pair,MixedPair.call,forest,rules,size] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       simp [gap] at z <;> simp [root] at ih ⊢ <;> exact ih z
  | down h _ r _ _ _ _ =>
    simp [sample,data,triple,pair,MixedPair.call,forest,rules,size] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       simp [Rule.Down,sample,data] at r <;> simp [root] <;> omega

end FrontierResearch.MixedCheck
