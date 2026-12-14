import FrontierResearch.SkipSites

namespace FrontierResearch.Skip
open Span Term Ty

/-- There is one set of lengths for all trees obtained, even
though each derivation may need a different number of prunings. -/
theorem lengths (l : n ≤ k+1) (d : Typable n (block m k u)) :
    ∃ h : Fin m → Nat, (∀ i, k+1 ≤ h i) ∧ ∀ t, Obtained u t → t.Fits k h := by
  obtain ⟨_,_,c,v⟩ := d
  obtain ⟨_,q⟩ := normalize v c
  obtain ⟨_,_,_,w,r,e⟩ := Difference.extract q
  obtain ⟨h,_,_,g,f,p⟩ := rowContext r (pruneClean c) w e
  refine ⟨h,g.long f,?_⟩
  intro t z
  obtain ⟨j,o⟩ := z.common l g f p
  obtain ⟨_,a⟩ := o j (Nat.le_refl j)
  have v := inputs g f j
  exact (measure l v.1 v.2 a).1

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
