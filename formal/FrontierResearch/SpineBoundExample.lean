import FrontierResearch.SpineBoundExact
import FrontierResearch.OverlapFail

namespace FrontierResearch.SpineBound
open Span Span.Tree Reserve Overlap Shell Term

/-- Keep the same body with d copies of x after z. The actual
projection can have any arity k+1 at least d+1. -/
def levelsAt (k d : Nat) (i : Fin 4) :=
  if i = 0 then 3*(k+1) else if i = 1 then 2*(k+1)
  else if i = 2 then 2*(k+1)-d else k+1

theorem copies (p : j ≤ k) :
    Good k (levelsAt k d) (chain j (.join (.slot 1) (.slot 3))) (k-j) := by
  induction j with
  | zero => exact .call .slot (by simp [levelsAt,height]; omega)
  | succ j ih =>
    have a := ih (by omega)
    rw [show k-j = k-(j+1)+1 by omega] at a
    exact .skip a .slot

theorem consistent (p : d ≤ k) (t) (ht : t ∈ entries d) :
    ∃ j, Good k (levelsAt k d) t j := by
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨_,.call .slot (by simp [height,levelsAt]; omega)⟩
  · exact ⟨_,.call (padded .slot d) (by rw [padHeight]; simp [height,levelsAt]; omega)⟩
  · exact ⟨_,copies p⟩

theorem passes (p : d ≤ k) : Pass k (entries d) := by
  refine ⟨levelsAt k d,?_,?_⟩
  · intro i
    unfold levelsAt
    split <;> first | omega | split <;> first | omega | split <;> omega
  · intro t ht
    obtain ⟨_,w⟩ := consistent p t ht
    exact (counts w).1

theorem chainLength (d j n : Nat) :
    short n (chain d (.join (.slot 1) (.slot 3))) j ↔ j+d+1 < n := by
  induction d generalizing j with
  | zero => simp only [chain,short]; omega
  | succ d ih => rw [chain,short,ih,short]; omega

theorem width (d n : Nat) : (∀ t ∈ entries d, short n t 0) ↔ d+1 < n := by
  have padOk (i : Fin 4) (p) (g : 0 < n) : short n (pad p (.slot i)) 0 := by
    induction p with
    | zero => exact g
    | succ p ih => exact ih
  constructor
  · intro v
    simpa using (chainLength d 0 n).mp (v _ (by simp [entries]))
  · intro l t ht
    simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · simp only [short]; omega
    · exact ⟨show 1 < n by omega,padOk 2 d (by omega)⟩
    · exact (chainLength d 0 n).mpr (by omega)

end FrontierResearch.SpineBound
