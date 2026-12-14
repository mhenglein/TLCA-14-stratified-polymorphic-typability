import FrontierResearch.JointSupplyShare

namespace FrontierResearch.JointSupply
open Term Ty MixedLower

theorem Compile.lower (w : Compile p s t e) : Lower (p+2) s t e := by
  induction w with
  | slot u =>
    intro Γ a b q x c g v
    obtain ⟨y,h,l⟩ := x.value u
    change a _ = witness (p+2) y at l
    refine .slot (valid (v.trim g)) ?_
    rw [l]
    exact lookup c g h (l ▸ x.present _) v
  | later _ ih =>
    intro Γ a b q x c g v
    obtain ⟨_,_,_,_,f,o,z,_⟩ := v.decompose
    have cl := f.reduced.forget.closed c
    have tr := f.reduced.trim g
    cases f with
    | lam _ _ k =>
      have r := ih x c g (Overlap.remove k)
      have j := Read.later (valid tr) r (by rw [arrow cl tr]; exact Link.refl _ _)
      exact j.change (after cl tr (j.tall x.present) o z) (valid (v.trim g))
  | join _ _ left right =>
    intro Γ a b q x c g v
    obtain ⟨_,_,_,_,f,o,z,_⟩ := v.decompose
    have cl := f.reduced.forget.closed c
    have tr := f.reduced.trim g
    cases f with
    | app d p =>
      have l := left x c g d
      have r := right x c g p
      have j := Read.join (valid tr) l r (by
        rw [arrow (d.forget.closed c) (d.trim g)]; exact Link.refl _ _)
        (MixedLower.call (d.trim g) (r.tall x.present))
      exact j.change (after cl tr (j.tall x.present) o z) (valid (v.trim g))
  | bind _ _ left right =>
    intro Γ a b q x c g v
    obtain ⟨_,_,_,_,f,o,z,_⟩ := v.decompose
    have cl := f.reduced.forget.closed c
    have tr := f.reduced.trim g
    cases f with
    | app d p =>
      obtain ⟨_,body⟩ := Relay.bodyAt d
      have r := left x c g p
      have h := x.lower (p.trim g) (r.present x.present)
      have l := right h (List.forall_mem_cons.mpr ⟨p.forget.closed c,c⟩)
        (List.forall_mem_cons.mpr ⟨p.trim g,g⟩) body
      exact .bind (valid (v.trim g)) r l (after cl tr (l.tall h.present) o z)
  | @call _ _ _ _ _ _ i w _ root ih =>
    intro Γ a b q x c g v
    obtain ⟨_,_,_,_,f,o,z,_⟩ := v.decompose
    have cl := f.reduced.forget.closed c
    have tr := f.reduced.trim g
    cases f with
    | app d p =>
      obtain ⟨_,e,y⟩ := x.function w
      obtain ⟨_,op⟩ := Redirect.lookupArrow d e
      have r := ih x c g p
      have l := y op (root.principal r x.valid).2 (r.present x.present)
      have tall := tallOf (x.valid i) (x.present i)
      rw [l.eq] at tall
      refine .bind (valid (v.trim g)) r (.slot (x.valid i) ?_) (l.trans (after cl tr tall o z))
      rw [pushSucc]
      exact Link.refl _ _
  | fn _ oa _ ob free f _ ia ib it =>
    intro Γ a b q x c g v
    obtain ⟨_,_,_,_,u,o,z,_⟩ := v.decompose
    have cl := u.reduced.forget.closed c
    have tr := u.reduced.trim g
    cases u with
    | app d p =>
      obtain ⟨_,body⟩ := Relay.bodyAt d
      obtain ⟨_,r,l⟩ := shareBody x c g ia oa ib ob free f p body
      have h := x.extendAt (t := .head _ _) r.valid (r.present x.present) l
      have k := it h (List.forall_mem_cons.mpr ⟨p.forget.closed c,c⟩)
        (List.forall_mem_cons.mpr ⟨p.trim g,g⟩) body
      exact .bind (valid (v.trim g)) r k (after cl tr (k.tall h.present) o z)

  | @use _ j _ _ _ i w _ del ih =>
    intro Γ a b q x c g v
    obtain ⟨_,_,_,_,f,o,z,_⟩ := v.decompose
    have cl := f.reduced.forget.closed c
    have tr := f.reduced.trim g
    cases f with
    | app d arg =>
      obtain ⟨y,e,k⟩ := x.input w
      change Shared p y (a i) (a j) at k
      obtain ⟨u,cu,tu,m,h⟩ := k
      obtain ⟨_,op⟩ := Redirect.lookupArrow d e
      obtain ⟨al,l⟩ := h op
      obtain ⟨_,arg'⟩ := restore c g del arg al cu tu
      have r := ih x c g arg'
      have tall := tallOf (x.valid j) (x.present j)
      rw [l.eq] at tall
      exact .check (valid (v.trim g)) r (by rw [m]; exact Link.refl _ _)
        (l.trans (after cl tr tall o z))
  | shared _ da _ uses f _ ia ib it =>
    intro Γ a b q x c g v
    obtain ⟨_,_,_,_,u,o,z,_⟩ := v.decompose
    have cl := u.reduced.forget.closed c
    have tr := u.reduced.trim g
    cases u with
    | app d arg =>
      obtain ⟨_,body⟩ := Relay.bodyAt d
      obtain ⟨_,_,r,l,fixed⟩ := common x c g ia da ib uses f arg body
      have e := x.pair (u := .atom 0) r.valid (r.present x.present) l.valid
        (l.present (pushAll (r.present x.present) x.present)) fixed True.intro
      have cy := List.forall_mem_cons.mpr ⟨arg.forget.closed c,c⟩
      have gy := List.forall_mem_cons.mpr ⟨arg.trim g,g⟩
      have c' : Clean (.scope 0) (.atom 0 :: _ :: Γ) :=
        List.forall_mem_cons.mpr ⟨True.intro,cy⟩
      have g' : TrimEnv (p+2) (.atom 0 :: _ :: Γ) :=
        List.forall_mem_cons.mpr ⟨True.intro,gy⟩
      obtain ⟨_,shifted⟩ := Overlap.stable c' g' (body.trim gy) (body.forget.shift cy)
      have k := it e c' g' shifted
      exact .bind (valid (v.trim g)) r (.bind k.valid l k (Link.refl _ _))
        (after cl tr (k.tall e.present) o z)

end FrontierResearch.JointSupply
