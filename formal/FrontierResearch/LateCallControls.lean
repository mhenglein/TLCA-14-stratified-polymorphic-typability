import FrontierResearch.LateCallSkip

namespace FrontierResearch.LateCall
open Span Span.Tree SpineBound

theorem loop (l : n ≤ q+1) (k) :
    edges n k (test q (v q q)) (v q q) (v q q) (k+1) := by
  have e := path q q 0
  rw [Nat.zero_add] at e
  have t : At (test q (v q q)) (.join (front q q) (.slot (v q q))) :=
    .entry List.mem_cons_self
  exact ⟨_,.send t e l (pairs _ (Nat.le_refl _)),
    by simpa only [result,Nat.zero_add] using
      Link.call (k := k) (f := .slot (v q q)) (a := .slot (v q q)) rfl⟩

/-- Change one final slot in an arbitrarily long call. The first
graph is always balanced. The new graph detects exactly the failure
at or below both the projection arity and the length of the call. -/
theorem contrast (p : 0 < q) (k) (pos : 2 ≤ n) :
    (∀ x, LateCall.Covered n k (test q x) ∧ Span.Quiet (graph k (test q x))) ∧
    Typable n (program k (test q (low q))) ∧
    (Typable n (program k (test q (v q q))) ↔ min (k+1) (q+1) < n) := by
  refine ⟨fun x => ⟨covered pos q k x,original k p x⟩,positive q k pos,?_,?_⟩
  · intro w
    by_cases l : n ≤ k+1 ∧ n ≤ q+1
    · have z := necessary l.1 w _ _ (.edge (loop l.2 k))
      omega
    · omega
  · intro h
    by_cases l : n ≤ k+1
    · exact (SpineBound.exact pos (small (by omega) _)).mpr (.inr (original k p _))
    · exact upper pos (.inl (by omega))

/-- Four inputs, arity two. The changed argument is read at the
fourth position. The operator now reaches the same slot it receives. -/
theorem beyond :
    ((front 3 3).result 1).2 = 2 ∧
    Typable 2 (program 1 (test 3 (low 3))) ∧
    ¬ Typable 2 (program 1 (test 3 (v 3 3))) ∧
    Typable 3 (program 1 (test 3 (v 3 3))) := by
  have a := (contrast (q := 3) (by decide) 1 (n := 2) (by decide)).2
  have b := (contrast (q := 3) (by decide) 1 (n := 3) (by decide)).2.2
  exact ⟨lastSkipped 1 (by decide),a.1,fun w => Nat.lt_irrefl _ (a.2.mp w),b.mpr (by decide)⟩

end FrontierResearch.LateCall
