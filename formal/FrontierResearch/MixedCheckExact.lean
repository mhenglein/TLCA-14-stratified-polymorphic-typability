import FrontierResearch.MixedCheckBalance

namespace FrontierResearch.MixedCheck
open Span TailClose MixedPair MixedClose

theorem second (pos : 2 ≤ n) (lc : n ≤ c+1) (la : n ≤ a+1)
    (lb : n ≤ b+1) (le : n ≤ e+1) :
    Span.Quiet (graph (sample n c a b e) 13) ∧
    MixedClose.test n (row c a b e) pair ∧
    (MixedClose.Unique (sample n c a b e) ↔ a = b) := by
  have h : ∀ i, i < 4 → n ≤ row c a b e i+1 := by
    intro i _
    match i with
    | 0 => exact lc
    | 1 => exact la
    | 2 => exact lb
    | _+3 => exact le
  have w := MixedPair.exact (Nat.le_trans (by decide : 1 ≤ 2) pos) lc la le b
  have q := quiet pos c a b e
  refine ⟨q,(MixedClose.exact pos h).mp w.2.1,?_⟩
  have z := (MixedClose.exact (ts := triple) pos h).symm.trans w.2.2
  exact (and_iff_right q).symm.trans z

theorem unequal :
    Span.Quiet (graph (sample 2 1 1 2 1) 13) ∧
    ¬ MixedClose.Unique (sample 2 1 1 2 1) := by
  have q := second (n := 2) (c := 1) (a := 1) (b := 2) (e := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨q.1,fun h => (by decide : 1 ≠ 2) (q.2.2.mp h)⟩

theorem uniform (pos : 2 ≤ n) (l : n ≤ k+1) (ts : List (Tree m)) :
    MixedClose.test n (fun _ => k) ts ↔ TailClose.test n k ts :=
  (MixedClose.exact pos (fun _ _ => l)).symm.trans (TailClose.exact pos)

theorem empty (pos : 2 ≤ n) (s : Nat → Nat) :
    MixedClose.test n s ([] : List (Tree 0)) := by
  apply (MixedClose.exact pos (by simp)).mp
  change Typable n (.lam (.var 0))
  exact ⟨[],_,by simp [Clean],.lam (a := bottom) Nat.zero_lt_one (.var rfl)⟩

end FrontierResearch.MixedCheck
