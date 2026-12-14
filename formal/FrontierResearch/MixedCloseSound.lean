import FrontierResearch.MixedCloseTransport

namespace FrontierResearch.MixedClose
open Span TailClose MixedLower

theorem Solution.edge (v : Solution x a) (u : TailClose.Inside 0 N x.rs)
    (p : Active x r k) : Move x.n r k a :=
  move (v.good _) (u _ p.1).2.2 (v.fits _ p.1) (fun w => v.mark u (p.2 w))

theorem Need.mark (h : Need x i d) : ∃ k, Mark x i d k := by
  cases h with
  | call p w => exact ⟨_,p.2 w⟩
  | up _ _ t | down _ _ t => exact ⟨_,t⟩

theorem Solution.long (v : Solution x a) (u : TailClose.Inside 0 N x.rs)
    (p : Need x i d) : (a i).long d := by
  induction p with
  | @call k r h w =>
    have z := v.fits r h.1
    simp only [Agree,w] at z
    exact (z k (v.mark u (h.2 w))).1
  | up h m t ih =>
    obtain ⟨_,w⟩ := m.mark
    exact ((v.edge u h).keep _ _ _ (v.mark u w) (v.mark u t)).mp ih
  | down h m t ih =>
    obtain ⟨_,w⟩ := m.mark
    exact ((v.edge u h).keep _ _ _ (v.mark u t) (v.mark u w)).mpr ih

theorem sound (u : TailClose.Inside 0 N x.rs)
    (p : Match x.n x.m x.s x.rs) : Pass x N := by
  obtain ⟨a,h,g,y⟩ := p
  have v : Solution x a := ⟨h,g,y⟩
  have z : ∀ i j d, graph x N i j d → (a i.val).height = (a j.val).height + d := by
    rintro i j d ⟨r,k,t,e,f,rfl⟩
    rw [e,f]
    exact (v.edge u t).eq
  refine ⟨?_,fun i d j k r q l =>
    (h i).1.same d j k (v.mark u q) (v.mark u l) (v.long u r)⟩
  intro i d w
  have := w.count (h := fun i => (a i.val).height) z
  omega

end FrontierResearch.MixedClose
