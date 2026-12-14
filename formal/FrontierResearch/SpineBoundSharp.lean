import FrontierResearch.SpineBoundExample

namespace FrontierResearch.SpineBound
open Span Span.Tree Overlap Reserve Shell Term

theorem exposed (p : d ≤ k) (w : n ≤ d+1) (pos : 0 < d) :
    Pool n 4 (fun _ => first k) (body d) (.app (.var 2) (.var 2)) := by
  have a : Find (.app (.var 0) (.var 1)) (body d) :=
    listed (ts := entries d) (t := .join (.slot 0) (.slot 1)) List.mem_cons_self
  have b := listed (ts := entries d) (t := .join (.slot 0) (pad d (.slot 2)))
    (by simp [entries])
  rw [term,atPad] at b
  have c := listed (ts := entries d) (t := chain d (.join (.slot 1) (.slot 3)))
    (by simp [entries])
  refine .reduce (.transfer (.see .start a) (.see .start b) (.see .start c)
    (by decide) ⟨k,0,by omega,.nil⟩ (by decide) ⟨_,.refl _,?_⟩ w (edit d _)) (Overlap.consume pos)
  rw [Redirect.arityFirst]
  omega

/-- The bound is sharp independently of the supplier arity.
Even closing the old graph under all C096 interventions fails. -/
theorem sharp (p : d ≤ k) (pos : 2 ≤ n) :
    Span.Quiet (Reveal.graphOf 4 k (body d)) ∧
    Span.Quiet (graph k (entries d)) ∧
    (Typable n (program k (entries d)) ↔ d+1 < n) := by
  have b := (passes p).quiet
  refine ⟨Reserve.balanced (consistent p),b,?_,fun a =>
    (SpineBound.exact pos ((width d n).mpr a)).mpr (.inr b)⟩
  intro u
  by_cases w : n ≤ d+1
  · exact (rejects (n := n) (k := k) (by omega)
      (necessary (exposed p w (by omega)) u)).elim
  · omega

/-- At arity five the two-input body already passes at three.
The three-input body still fails, despite identical arity. -/
theorem controls :
    ¬ Typable 2 (program 4 (entries 1)) ∧ Typable 3 (program 4 (entries 1)) ∧
    ¬ Typable 3 (program 4 (entries 2)) ∧ Typable 4 (program 4 (entries 2)) := by
  exact ⟨fun v => Nat.lt_irrefl 2 ((sharp (by decide) (by decide)).2.2.mp v),
    (sharp (by decide) (by decide)).2.2.mpr (by decide),
    fun v => Nat.lt_irrefl 3 ((sharp (by decide) (by decide)).2.2.mp v),
    (sharp (by decide) (by decide)).2.2.mpr (by decide)⟩

end FrontierResearch.SpineBound
