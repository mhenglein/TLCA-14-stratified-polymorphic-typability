import FrontierResearch.RevealOpen

namespace FrontierResearch.Reveal
open Span Skip Term Ty

theorem Closure.common {t : Tree m} {h : Fin m → Nat} (z : Closure k u t)
    (l : n ≤ k+1) (g : Given n k 0 h Γ) (c : Clean (.scope 0) Γ) (d : Deriv n Γ u b) :
    ∃ j, ∀ r ≥ j, ∃ a, Deriv n (stage n Γ r) (t.term 0) a := by
  induction z with
  | see s p => exact ⟨_,fun _ e => observeAt d c s p e⟩
  | @reveal _ j _ _ _ _ v s p ih =>
    obtain ⟨b,w⟩ := ih
    obtain ⟨_,q⟩ := w b (Nat.le_refl _)
    obtain ⟨f,y⟩ := inputs g c b
    refine ⟨b+j,?_⟩
    intro r e
    rw [show r = b+(r-b) by omega,add]
    exact observeAt (v.preserve f y q) y s p (by omega)
  | @copy _ _ i _ _ _ _ _ donor target a b =>
    obtain ⟨j,a⟩ := a
    obtain ⟨p,b⟩ := b
    refine ⟨max j p,?_⟩
    intro r e
    obtain ⟨_,x⟩ := a r (by omega)
    obtain ⟨_,y⟩ := b r (by omega)
    obtain ⟨f,w⟩ := inputs g c r
    obtain ⟨_,v,q,_⟩ := f i
    have z := (firstLocked q w l).2
    exact ⟨_,(target.route w y v z).2 (donor.route w x v z).1⟩

theorem lengths (l : n ≤ k+1) (d : Typable n (block m k u)) :
    ∃ h : Fin m → Nat, (∀ i, k+1 ≤ h i) ∧ ∀ t, Closure k u t → t.Fits k h := by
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

def graphOf (m k : Nat) (u : Term) : Graph m :=
  fun i j d => ∃ t, Closure k u t ∧ Tree.Link k t i j d

theorem quiet (l : n ≤ k+1) (d : Typable n (block m k u)) :
    Span.Quiet (graphOf m k u) := by
  obtain ⟨h,_,p⟩ := lengths l d
  intro i e w
  have q := w.count (h := h) fun _ _ _ ⟨t,z,x⟩ => x.count (p t z)
  omega

theorem necessary (l : n ≤ k+1) (d : Typable n f) (s : Steps j f v)
    (b : Inside (block m k u) v) : Span.Quiet (graphOf m k u) :=
  quiet l ((d.steps s).inside b)

end FrontierResearch.Reveal
