import FrontierResearch.OverlapFamily

namespace FrontierResearch.Overlap
open Span Span.Tree Reserve Shell Term Relay

theorem peel (l : j ≤ k) :
    Run (Reveal.feed j (.app (hold (k+1) (.var 2)) (.var 3))) (hold (k-j) (.var 2)) := by
  induction j with
  | zero =>
    have b := Beta.root (b := (hold k (.var 2)).shift) (u := .var 3)
    rw [eraseArgument] at b
    exact .one b
  | succ j ih =>
    have r := ih (by omega)
    rw [show k-j = k-(j+1)+1 by omega,hold] at r
    have b := Beta.root (b := (hold (k-(j+1)) (.var 2)).shift) (u := .var 2)
    rw [eraseArgument] at b
    exact r.fn.trans (.one b)

theorem consume (p : 0 < k) :
    Run (Reveal.feed k (.app (hold k (.var 2)) (.var 3))) (.app (.var 2) (.var 2)) := by
  cases k with
  | zero => contradiction
  | succ k =>
    have r := peel (Nat.le_refl k)
    rw [Nat.sub_self,hold] at r
    exact r.fn

theorem conflict (p : 0 < k) (l : n ≤ k+1) :
    Pool n 4 (fun _ => first k) (body k) (.app (.var 2) (.var 2)) := by
  have a : Find (.app (.var 0) (.var 1)) (body k) :=
    listed (ts := entries k) (t := .join (.slot 0) (.slot 1)) List.mem_cons_self
  have b := listed (ts := entries k) (t := .join (.slot 0) (pad k (.slot 2)))
    (by simp [entries])
  rw [term,atPad] at b
  have c := listed (ts := entries k) (t := chain k (.join (.slot 1) (.slot 3)))
    (by simp [entries])
  refine .reduce (.transfer (.see .start a) (.see .start b) (.see .start c)
    (by decide) ⟨k,0,l,.nil⟩ (by decide) ⟨_,.refl _,?_⟩ l (edit k _)) (consume p)
  exact Nat.le_of_eq (Redirect.arityFirst k).symm

theorem rejects (l : n ≤ k+1) :
    ¬ Typable n (Span.block 4 k (.app (.var 2) (.var 2))) := by
  intro w
  obtain ⟨h,_,g⟩ := Span.required l w
  have c := g (t := .join (.slot 2) (.slot 2)) .nil (.here rfl)
  simp [Fits,lengthAt,result] at c

/-- A balanced graph for the entire earlier closure at every k,
but a failure at all orders from two through the projection arity. -/
theorem separation (k) (pos : 2 ≤ n) :
    Span.Quiet (Reveal.graphOf 4 k (body k)) ∧
    (Typable n (program k (entries k)) ↔ k+2 ≤ n) := by
  refine ⟨survives k,?_,fun l => upper pos (.inl l)⟩
  intro w
  by_cases l : n ≤ k+1
  · exact (rejects l (necessary (conflict (by omega) l) w)).elim
  · omega

end FrontierResearch.Overlap
