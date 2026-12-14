import FrontierResearch.JointSupplyEnv

namespace FrontierResearch.JointSupply
open Term Ty MixedLower

def Lower (n : Nat) (s : Modes m) (t : Term) (e : Expr m) :=
  ∀ ⦃Γ a b q⦄, Env n (From n) s Γ a → Clean (.scope 0) Γ → TrimEnv n Γ →
    Reduced n Γ t b q → Read n a e (witness n b)

/-- Use an actual occurrence, without assuming that its local context
or its result type was that of the entire receiver. -/
theorem firstUse (f : Overlap.Find (.app (.var 0) u.shift) t)
    (v : Reduced n (y::Γ) t b q) :
    ∃ x z k p, Opens n y (.arr x z) k ∧ Reduced n Γ u x p := by
  obtain ⟨_,_,w⟩ := Overlap.seen f v
  obtain ⟨_,_,_,_,d,_⟩ := w.decompose
  cases d with
  | app g a =>
    obtain ⟨_,o⟩ := Redirect.lookupArrow g rfl
    exact ⟨_,_,_,_,o,Overlap.remove a⟩

/-- The body is read anew at each possible opening. Both the parameter
and the result are then pulled back to the same two suffixes. -/
theorem shareBody {s : Modes m} {a : Fin m → Series}
    (x : Env n (From n) s Γ a) (c : Clean (.scope 0) Γ) (g : TrimEnv n Γ)
    (ia : Lower n s u e) (oa : Origin e i d)
    (ib : Lower n (extend s none) b h) (ob : Origin h j k)
    (f : Overlap.Find (.app (.var 0) u.shift) t)
    (p : Reduced n Γ (.lam b) y q) (v : Reduced n (y::Γ) t z q') :
    ∃ w, Read n a (.bind e h) w ∧ Handles n y ((a i).drop d) w := by
  obtain ⟨_,_,_,_,o,l⟩ := firstUse f v
  obtain ⟨r,m⟩ := oa.principal (ia x c g l) x.valid
  let D := (a i).drop d
  let Q := ((push D a) j).drop k
  have ok := pushAll r.valid x.valid
  have all : ∀ ⦃u' v' j'⦄, Opens n y (.arr u' v') j' → Link n D (witness n u') →
      Present (witness n u') →
      Read n (push D a) h Q ∧ Link n Q (witness n v') := by
    intro u' v' j' op e' pr
    obtain ⟨_,w⟩ := Tail.openAll op c p
    obtain ⟨_,b'⟩ := Relay.bodyAt w
    have cl := (w.forget.closed c).1
    have tr := (w.trim g).1
    have read := ib (x.lower tr pr) (List.forall_mem_cons.mpr ⟨cl,c⟩)
      (List.forall_mem_cons.mpr ⟨tr,g⟩) b'
    exact ob.principal (pullInput e' read) ok
  have a0 := (all o m ((ia x c g l).present x.present)).1
  exact ⟨Q,.bind a0.valid r a0 (Link.refl _ _),fun _ _ _ u v h => (all u v h).2⟩

theorem Compile.lower (w : Compile s t e) (n) : Lower n s t e := by
  induction w with
  | slot u =>
    intro Γ a b q x c g v
    obtain ⟨y,h,l⟩ := x.value u
    change a _ = witness n y at l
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
  | fn _ oa _ ob f _ ia ib it =>
    intro Γ a b q x c g v
    obtain ⟨_,_,_,_,u,o,z,_⟩ := v.decompose
    have cl := u.reduced.forget.closed c
    have tr := u.reduced.trim g
    cases u with
    | app d p =>
      obtain ⟨_,body⟩ := Relay.bodyAt d
      obtain ⟨_,r,l⟩ := shareBody x c g ia oa ib ob f p body
      have h := x.extendAt (t := some (_, _)) r.valid (r.present x.present) l
      have k := it h (List.forall_mem_cons.mpr ⟨p.forget.closed c,c⟩)
        (List.forall_mem_cons.mpr ⟨p.trim g,g⟩) body
      exact .bind (valid (v.trim g)) r k (after cl tr (k.tall h.present) o z)

end FrontierResearch.JointSupply
