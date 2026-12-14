import FrontierResearch.SpineBoundBuild

namespace FrontierResearch.SpineBound
open Span Span.Tree

theorem realize {ts : List (Tree m)} {h : Fin m → Nat} (pos : 2 ≤ n) (le : n ≤ k+1)
    (g : ∀ i, k+1 ≤ h i) (e : ∀ t ∈ ts, FitsMore k n h t) :
    Typable n (program k ts) := by
  apply assemble (a := fun i => supplier n k (h i)) (by omega) (fun i => supply le (g i))
  intro Γ c s t ht
  exact ⟨_,read pos le g (e t ht) c s (as := []) (Nat.zero_le _)
    (by simp [Wants]) (by simp [Clean])⟩

/-- No copy, supply or graph closure is needed below the cutoff.
The original graph sees the first inputs even in discarded code. -/
theorem exact {ts : List (Tree m)} (pos : 2 ≤ n) (w : ∀ t ∈ ts, short n t 0) :
    Typable n (program k ts) ↔ k+2 ≤ n ∨ Span.Quiet (graph k ts) := by
  by_cases le : n ≤ k+1
  · constructor
    · exact fun d => .inr (lower le d).quiet
    · rintro (hi | q)
      · omega
      obtain ⟨h,g,f,_⟩ := lengths q k 0
      exact realize pos le g fun t e => enough (w t e)
        (ofLinks fun i j d l => f i j d ⟨t,e,l⟩)
  · have hi : k+2 ≤ n := by omega
    exact ⟨fun _ => .inl hi,fun _ => upper pos (.inl hi)⟩

end FrontierResearch.SpineBound
