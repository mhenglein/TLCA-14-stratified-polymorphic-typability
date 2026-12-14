import FrontierResearch.OverlapFail

namespace FrontierResearch.Overlap
open Span Span.Tree Term

theorem orderTwo :
    Span.Quiet (Reveal.graphOf 4 1 (body 1)) ∧
    ¬ Typable 2 (program 1 (entries 1)) ∧ Typable 3 (program 1 (entries 1)) :=
  ⟨survives 1,fun w => by have := (separation 1 (n := 2) (by decide)).2.mp w; omega,
    (separation 1 (n := 3) (by decide)).2.mpr (by decide)⟩

/-- At d=0 the guard permits orders at most one. Here all four
slots receive I, and the last application is y z. Changing y to x
still gives a valid block. No final x is available to form x x. -/
theorem emptyDelay :
    Pool 1 4 (fun _ => first 0) (body 0) (.app (.var 2) (.var 3)) ∧
    Typable 1 (program 0 (entries 0)) ∧
    Typable 1 (Span.block 4 0 (.app (.var 2) (.var 3))) := by
  have a := listed (ts := entries 0) (t := .join (.slot 0) (.slot 1)) List.mem_cons_self
  have b := listed (ts := entries 0) (t := .join (.slot 0) (.slot 2))
    (by simp [entries,Reserve.pad])
  have c := listed (ts := entries 0) (t := .join (.slot 1) (.slot 3))
    (by simp [entries,chain])
  have q : Pool 1 4 (fun _ => first 0) (body 0) (.app (.var 2) (.var 3)) :=
    .transfer (d := 0) (v := .var 2) (r := 0) (i := 1) (.see .start a) (.see .start b)
      (.see .start c) (by decide) ⟨0,0,Nat.le_refl _,.nil⟩ (by decide)
      ⟨_,.refl _,Nat.le_refl _⟩ (Nat.le_refl _) (.fn .hit)
  have w : Typable 1 (program 0 (entries 0)) := by
    let g : Difference.Graph := [(0,1),(0,2),(1,3)]
    change Typable 1 (Difference.program 4 0 g)
    apply (Difference.exact (by decide) (by simp [Difference.Fits,g])).mpr
    exact .inr ⟨fun i => if i = 0 then 2 else if i = 3 then 0 else 1,by simp [g]⟩
  exact ⟨q,w,necessary q w⟩

end FrontierResearch.Overlap
