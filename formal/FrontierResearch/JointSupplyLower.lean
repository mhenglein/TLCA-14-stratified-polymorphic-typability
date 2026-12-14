import FrontierResearch.JointSupplyShare

namespace FrontierResearch.JointSupply
open Term Ty MixedLower

/-- No preliminary choice of an occurrence is needed. If no opening
supported this name, the receiver could be read with two arbitrary
rows. The control condition would then forbid its mandatory check. -/
theorem used {s : Modes m} (v : Env (p+2) (From (p+2)) s Γ a)
    (it : Lower (p+2) (double s) t e) (seen : ¬ Loose e 1)
    (c : Clean (.scope 0) (.atom 0 :: y :: Γ)) (g : TrimEnv (p+2) (.atom 0 :: y :: Γ))
    (h : Reduced (p+2) (.atom 0 :: y :: Γ) t b q) : Supports p y := by
  apply Classical.byContradiction
  intro bad
  let row : Series := ⟨1,fun _ _ => False,fun _ => False⟩
  have ok : MixedClose.Good (p+2) row :=
    ⟨⟨fun _ _ z => z.elim,fun _ _ _ z => z.elim⟩,Nat.zero_lt_one⟩
  have val := (padGood (by omega) ok).1
  have mark := padPresent (p+2) row
  have dummy := v.pair (u := .atom 0) (y := y) val mark val mark
    (fun sup => (bad sup).elim) True.intro
  exact seen ((it dummy c g h).2 1 y rfl bad)

theorem Compile.lower (w : Compile p s t e) : Lower (p+2) s t e := by
  induction w with
  | slot u =>
    intro Γ a b q x c g v
    obtain ⟨y,h,l⟩ := x.value u
    change a _ = witness (p+2) y at l
    refine ⟨.slot (valid (v.trim g)) ?_,fun _ _ _ _ => True.intro⟩
    rw [l]
    exact lookup c g h (l ▸ x.present _) v
  | later _ ih =>
    intro Γ a b q x c g v
    obtain ⟨_,_,_,_,f,o,z,_⟩ := v.decompose
    have cl := f.reduced.forget.closed c
    have tr := f.reduced.trim g
    cases f with
    | lam _ _ k =>
      obtain ⟨r,safe⟩ := ih x c g (Overlap.remove k)
      have j := Read.later (valid tr) r (by rw [arrow cl tr]; exact Link.refl _ _)
      exact ⟨j.change (after cl tr (j.tall x.present) o z) (valid (v.trim g)),safe⟩
  | join _ _ left right =>
    intro Γ a b q x c g v
    obtain ⟨_,_,_,_,f,o,z,_⟩ := v.decompose
    have cl := f.reduced.forget.closed c
    have tr := f.reduced.trim g
    cases f with
    | app d p =>
      obtain ⟨l,sf⟩ := left x c g d
      obtain ⟨r,st⟩ := right x c g p
      have j := Read.join (valid tr) l r (by
        rw [arrow (d.forget.closed c) (d.trim g)]; exact Link.refl _ _)
        (MixedLower.call (d.trim g) (r.tall x.present))
      exact ⟨j.change (after cl tr (j.tall x.present) o z) (valid (v.trim g)),
        fun i t u a => ⟨sf i t u a,st i t u a⟩⟩
  | bind _ _ left right =>
    intro Γ a b q x c g v
    obtain ⟨_,_,_,_,f,o,z,_⟩ := v.decompose
    have cl := f.reduced.forget.closed c
    have tr := f.reduced.trim g
    cases f with
    | app d p =>
      obtain ⟨_,body⟩ := Relay.bodyAt d
      obtain ⟨r,sf⟩ := left x c g p
      have h := x.lower (p.trim g) (r.present x.present)
      obtain ⟨l,st⟩ := right h (List.forall_mem_cons.mpr ⟨p.forget.closed c,c⟩)
        (List.forall_mem_cons.mpr ⟨p.trim g,g⟩) body
      exact ⟨.bind (valid (v.trim g)) r l (after cl tr (l.tall h.present) o z),sf.bind st⟩
  | @call _ _ _ _ _ _ i w _ root ih =>
    intro Γ a b q x c g v
    obtain ⟨_,_,_,_,f,o,z,_⟩ := v.decompose
    have cl := f.reduced.forget.closed c
    have tr := f.reduced.trim g
    cases f with
    | app d p =>
      obtain ⟨_,e,y⟩ := x.function w
      obtain ⟨_,op⟩ := Redirect.lookupArrow d e
      obtain ⟨r,safe⟩ := ih x c g p
      have l := y op (root.principal r x.valid).2 (r.present x.present)
      have tall := tallOf (x.valid i) (x.present i)
      rw [l.eq] at tall
      refine ⟨.bind (valid (v.trim g)) r (.slot (x.valid i) ?_) (l.trans (after cl tr tall o z)),
        fun j t u a => ⟨safe j t u a,True.intro⟩⟩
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
      obtain ⟨_,r,l,sf⟩ := shareBody x c g ia oa ib ob free f p body
      have h := x.extendAt (t := .head _ _) r.valid (r.present x.present) l
      obtain ⟨k,st⟩ := it h (List.forall_mem_cons.mpr ⟨p.forget.closed c,c⟩)
        (List.forall_mem_cons.mpr ⟨p.trim g,g⟩) body
      exact ⟨.bind (valid (v.trim g)) r k (after cl tr (k.tall h.present) o z),sf.bind st⟩

  | @use _ j _ _ _ i w _ del ih =>
    intro Γ a b q x c g v
    obtain ⟨_,_,_,_,f,o,z,_⟩ := v.decompose
    have cl := f.reduced.forget.closed c
    have tr := f.reduced.trim g
    cases f with
    | app d arg =>
      obtain ⟨y,e,k⟩ := x.input w
      obtain ⟨_,op⟩ := Redirect.lookupArrow d e
      have sup : Supports p y := by
        refine ⟨_,_,_,op,(ih x c g arg).1.present x.present,?_⟩
        intro t ct gt aligned
        obtain ⟨_,typed⟩ := restore c g del arg aligned ct gt
        exact (ih x c g typed).1.present x.present
      change Supports p y → Shared p y (a i) (a j) at k
      obtain ⟨u,cu,tu,m,h⟩ := k sup
      obtain ⟨al,l⟩ := h op
      obtain ⟨_,arg'⟩ := restore c g del arg al cu tu
      obtain ⟨r,safe⟩ := ih x c g arg'
      have tall := tallOf (x.valid j) (x.present j)
      rw [l.eq] at tall
      refine ⟨.check (valid (v.trim g)) r (by rw [m]; exact Link.refl _ _)
        (l.trans (after cl tr tall o z)),?_⟩
      intro b t z bad
      refine ⟨?_,safe b t z bad⟩
      rintro rfl
      rw [e] at z
      cases z
      exact bad sup
  | shared _ uses _ seen ib it =>
    intro Γ a b q x c g v
    obtain ⟨_,_,_,_,u,o,z,_⟩ := v.decompose
    have cl := u.reduced.forget.closed c
    have tr := u.reduced.trim g
    cases u with
    | app d arg =>
      obtain ⟨_,body⟩ := Relay.bodyAt d
      have cy := List.forall_mem_cons.mpr ⟨arg.forget.closed c,c⟩
      have gy := List.forall_mem_cons.mpr ⟨arg.trim g,g⟩
      have c' : Clean (.scope 0) (.atom 0 :: _ :: Γ) :=
        List.forall_mem_cons.mpr ⟨True.intro,cy⟩
      have g' : TrimEnv (p+2) (.atom 0 :: _ :: Γ) :=
        List.forall_mem_cons.mpr ⟨True.intro,gy⟩
      obtain ⟨_,shifted⟩ := Overlap.stable c' g' (body.trim gy) (body.forget.shift cy)
      have sup := used x it seen c' g' shifted
      obtain ⟨_,_,r,l,fixed,sf⟩ := common x c g ib uses arg sup
      have e := x.pair (u := .atom 0) r.valid (r.present x.present) l.valid
        (l.present (pushAll (r.present x.present) x.present)) (fun _ => fixed) True.intro
      obtain ⟨k,st⟩ := it e c' g' shifted
      refine ⟨.bind (valid (v.trim g)) r (.bind k.valid l k (Link.refl _ _))
        (after cl tr (k.tall e.present) o z),?_⟩
      exact fun i y t bad => ⟨True.intro,(sf i y t bad).2,st i.succ.succ y t bad⟩

end FrontierResearch.JointSupply
