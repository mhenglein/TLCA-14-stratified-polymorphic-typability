import FrontierResearch.RevealWalk

namespace FrontierResearch.Skip
open Span Term Ty

theorem Obtained.common {t : Tree m} {h : Fin m → Nat} (z : Obtained u t)
    (l : n ≤ k+1) (g : Given n k 0 h Γ) (c : Clean (.scope 0) Γ) (d : Deriv n Γ u b) :
    ∃ j, ∀ r ≥ j, ∃ a, Deriv n (stage n Γ r) (t.term 0) a := by
  exact (Reveal.Closure.start z).common l g c d

/-- There is one set of lengths for all trees obtained, even
though each derivation may need a different number of prunings. -/
theorem lengths (l : n ≤ k+1) (d : Typable n (block m k u)) :
    ∃ h : Fin m → Nat, (∀ i, k+1 ≤ h i) ∧ ∀ t, Obtained u t → t.Fits k h := by
  obtain ⟨h,p,q⟩ := Reveal.lengths l d
  exact ⟨h,p,fun t z => q t (.start z)⟩

def expanded (m k : Nat) (u : Term) : Graph m :=
  fun i j d => ∃ t, Obtained u t ∧ Tree.Link k t i j d

theorem quiet (l : n ≤ k+1) (d : Typable n (block m k u)) :
    Span.Quiet (expanded m k u) := by
  obtain ⟨h,_,p⟩ := lengths l d
  intro i e w
  have q := w.count (h := h) fun _ _ _ ⟨t,z,x⟩ => x.count (p t z)
  omega

theorem necessary (l : n ≤ k+1) (d : Typable n f) (s : Steps j f v)
    (b : Inside (block m k u) v) : Span.Quiet (expanded m k u) :=
  quiet l ((d.steps s).inside b)

end FrontierResearch.Skip
