import FrontierResearch.RevealInert

namespace FrontierResearch.Reveal
open Span Span.Tree Skip Term

def choice (i : Fin 5) : Tree 5 := if i = 0 then waiting else .slot 0

def height (k : Nat) (i : Fin 5) := if i = 3 then 4*(k+1) else row k 1 i

theorem compound (j) (t a : Tree 5) (i) :
    Skip.trail j (.join t a) ≠ .slot i := by cases j <;> intro e <;> cases e

theorem skipAll {t a : Tree 5} (p : Fixed choice (.join t a))
    (q : Fits k (height k) (.join t a)) (r : (join t a).result k = (i,d)) (l : j ≤ d) :
    Fixed choice (Skip.trail j (.join t a)) ∧ Fits k (height k) (Skip.trail j (.join t a)) := by
  induction j with
  | zero => exact ⟨p,q⟩
  | succ j ih =>
    obtain ⟨f,v⟩ := ih (by omega)
    refine ⟨⟨f,True.intro,fun i e => (compound j t a i e).elim⟩,v,True.intro,?_⟩
    have w := pending (j := j) r (by omega)
    rw [w]
    simp [show d-j ≠ 0 by omega]

theorem hiddenFits (k : Nat) :
    Fixed choice (hidden k) ∧ Fits k (height k) (hidden k) := by
  let b : Tree 5 := .join (.slot 3) (.slot 0)
  have r : b.result k = (0,k) := rfl
  have p : Fixed choice b := by simp [b,Fixed,choice]
  have q : Fits k (height k) b := by
    simp [b,Fits,lengthAt,result,height,row]; omega
  obtain ⟨f,v⟩ := skipAll p q r (Nat.le_refl k)
  refine ⟨⟨f,True.intro,fun i e => (compound _ _ _ i e).elim⟩,v,True.intro,?_⟩
  have w := pending (j := k) r (Nat.le_refl k)
  change (result k (Skip.trail k b)).2 = 0 → lengthAt k _ (Skip.trail k b) = _
  simp [lengthAt,w,result,height,row]; omega

theorem waitingFits (k : Nat) :
    Fixed choice (ask k waiting 1) ∧ Fits k (height k) (ask k waiting 1) := by
  let b : Tree 5 := .join (.slot 0) waiting
  have r : b.result k = (2,k+1) := rfl
  have p : Fixed choice b := by simp [b,Fixed,choice,waiting]
  have q : Fits k (height k) b := by
    simp [b,Fits,lengthAt,result,height,row,waiting]; omega
  obtain ⟨f,v⟩ := skipAll p q r (j := k) (by omega)
  refine ⟨⟨f,True.intro,fun i e => (compound _ _ _ i e).elim⟩,v,True.intro,?_⟩
  have w := pending (j := k) r (by omega)
  change (result k (Skip.trail k b)).2 = 0 → _
  simp [w]

theorem survives (k) : Span.Quiet (expanded 5 k (body k)) := by
  apply balanced (ts := tests k) (h := height k) (q := choice) (normal k)
  simpa [tests] using And.intro (hiddenFits k) (waitingFits k)

end FrontierResearch.Reveal
