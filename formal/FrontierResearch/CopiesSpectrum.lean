import FrontierResearch.CopiesOrder
import FrontierResearch.CopiesShort

namespace FrontierResearch.Copies
open Ty Term Overlay

/-- Vary j while leaving every symbol of the graph term unchanged. -/
theorem threeSpectrum (n : Nat) (pos : 2 ≤ n) (es : List (Fin m × Fin m)) (j : Nat) :
    Typable j (threeTerm n es) ↔
      m = 0 ∨ n < j ∨ (n ≤ j ∧ ThreeColourable es) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [threeTerm,Nat.add_sub_cancel,hitSpectrum pos,graphHit]
    have eq : (List.finRange m).map palette = [] ↔ m = 0 := by
      constructor
      · intro h
        simpa using congrArg List.length h
      · intro h
        subst m
        rfl
    rw [eq]
    rfl

theorem graphBelow (pos : 2 ≤ n) (nonempty : 0 < m) (es : List (Fin m × Fin m)) :
    ¬ Typable (n-1) (threeTerm n es) := by
  rw [threeSpectrum n pos]
  omega

theorem graphAbove (pos : 2 ≤ n) (es : List (Fin m × Fin m)) :
    Typable (n+1) (threeTerm n es) :=
  (threeSpectrum n pos es _).mpr (.inr (.inl (by omega)))

theorem adjacent (below : ¬ Typable (n-1) t) (atN : Typable n t ↔ P)
    (above : Typable (n+1) t) (j : Nat) :
    Typable j t ↔ n < j ∨ (n ≤ j ∧ P) := by
  constructor
  · intro h
    by_cases a : n < j
    · exact .inl a
    have b : ¬ j ≤ n-1 := fun le => below (monotone (n := j) le h)
    exact .inr ⟨by omega,atN.mp (monotone (by omega) h)⟩
  · rintro (h|⟨le,p⟩)
    · exact monotone h above
    · exact monotone le (atN.mpr p)

/-- The closed term with just two maximal reduction lengths keeps the
full order distinction, including failure at one when n is two. -/
theorem shortSpectrum (n : Nat) (pos : 2 ≤ n) (nonempty : 0 < m)
    (es : List (Fin m × Fin m)) (j : Nat) :
    Typable j (Hide.hide (n-1) (threeTerm n es)) ↔
      n < j ∨ (n ≤ j ∧ ThreeColourable es) := by
  refine adjacent ?_ (shortGraph n pos es).2.2.2 ?_ j
  · intro h
    exact graphBelow pos nonempty es (Hide.recover (by omega) (by omega) h)
  · exact Hide.shareBox (by omega) _ (graphAbove pos es)

/-- Keep the original receiver argument, even if n and the test
order are on different sides of the change of code at four. -/
theorem codeBelow (pos : 1 ≤ j) (le : j ≤ n)
    (h : Typable j (.app Universal.receiver (Universal.code n t))) : Typable j t := by
  apply Hide.unpack pos
  apply Universal.single.mp
  have u := Universal.single.mpr h
  unfold Universal.code Universal.item at u
  by_cases high : 4 ≤ n
  · simp only [if_pos high] at u
    exact Universal.readHigh List.mem_cons_self u
  · simp only [if_neg high] at u
    exact Universal.readLow pos (by omega) List.mem_cons_self u

theorem codeAbove (pos : 2 ≤ j) (le : n ≤ j) (h : Typable j t) :
    Typable j (.app Universal.receiver (Universal.code n t)) := by
  have u := Universal.single.mpr ((Square.ready pos).mpr h)
  apply Universal.single.mp
  unfold Universal.code Universal.item
  split
  · exact Universal.buildHigh (by omega) u
  · exact Universal.buildLow pos u

theorem receiverSpectrum (n : Nat) (pos : 2 ≤ n) (nonempty : 0 < m)
    (es : List (Fin m × Fin m)) (j : Nat) :
    Typable j (.app Universal.receiver (Universal.code n (threeTerm n es))) ↔
      n < j ∨ (n ≤ j ∧ ThreeColourable es) := by
  refine adjacent ?_ (receiverGraph n pos es).2.2.2 ?_ j
  · exact fun h => graphBelow pos nonempty es (codeBelow (by omega) (by omega) h)
  · exact codeAbove (by omega) (by omega) (graphAbove pos es)

end FrontierResearch.Copies
