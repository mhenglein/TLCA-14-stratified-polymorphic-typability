import FrontierResearch.JointSupplyScope

namespace FrontierResearch.JointSupply
open Term Ty MixedLower

/-- The body is read anew at each possible opening. Both the parameter
and the result are then pulled back to the same two suffixes. -/
theorem shareBody {s : Modes m} {a : Fin m → Series}
    (x : Env n (From n) s Γ a) (c : Clean (.scope 0) Γ) (g : TrimEnv n Γ)
    (ib : Lower n (extend s .value) b h) (ob : Origin h j k) (free : Loose h 0)
    (p : Reduced n Γ (.lam b) y q) (sup : HeadSupport n y (a i) d) :
    ∃ w, Read n a (.bind (spur i d) h) w ∧ Handles n y ((a i).drop d) w ∧
      ∀ l, Missing n s Γ a l → Absent h l.succ := by
  obtain ⟨feeds,_,_,_,o,m,pr⟩ := sup
  have r := readSpur (x.valid i) feeds
  let D := (a i).drop d
  let Q := ((push D a) j).drop k
  have ok := pushAll r.valid x.valid
  have all : ∀ ⦃u' v' j'⦄, Opens n y (.arr u' v') j' → Link n D (witness n u') →
      Present (witness n u') →
      (Read n (push D a) h Q ∧ Link n Q (witness n v')) ∧
      ∀ l, Missing n s Γ a l → Absent h l.succ := by
    intro u' v' j' op e' pr
    obtain ⟨_,w⟩ := Tail.openAll op c p
    obtain ⟨_,b'⟩ := Relay.bodyAt w
    have cl := (w.forget.closed c).1
    have tr := (w.trim g).1
    have read := ib (x.lower tr pr) (List.forall_mem_cons.mpr ⟨cl,c⟩)
      (List.forall_mem_cons.mpr ⟨tr,g⟩) b'
    exact ⟨ob.principal (pullInput e' free read.1) ok,fun i z => read.2 _ z.next⟩
  obtain ⟨⟨a0,_⟩,cBody⟩ := all o m pr
  exact ⟨Q,.bind a0.valid r a0 (Link.refl _ _),fun _ _ _ u v h => (all u v h).1.2,
    cBody⟩

/-- Restore a delayed argument at the original domain. Removal of the
first p domains does not remove their intervening quantifiers. -/
theorem restore (c : Clean (.scope 0) Γ) (g : TrimEnv n Γ) (u : delayed p t)
    (v : Reduced n Γ t a q) (e : Redirect.Aligned p b a) (cb : Closed b) (gb : Trim n b) :
    ∃ j, Reduced n Γ t b j := by
  obtain ⟨_,rfl⟩ := u
  exact Overlap.stable c g gb (Overlap.domains v c (v.trim g) e.symm cb gb)

/-- Once the first actual input supplies a sufficiently long domain,
read the supplier at its original arrow, before generalizing it.
Every other first input can use the very same domain. -/
theorem common {s : Modes m} {a : Fin m → Series}
    (x : Env (p+2) (From (p+2)) s Γ a) (c : Clean (.scope 0) Γ) (g : TrimEnv (p+2) Γ)
    (ib : Lower (p+2) (extend s .value) b h) (uses : Acts 0 (p+1) h)
    (d : Reduced (p+2) Γ (.lam b) y q) (sup : Supports p y) :
    ∃ r w, Read (p+2) a .blank r ∧ Read (p+2) (push r a) h w ∧ Shared p y r w ∧
      ∀ l, Missing (p+2) s Γ a l → Absent h l.succ := by
  obtain ⟨u0,_,_,o,pr,reach⟩ := sup
  have tall : p+2 ≤ u0.rightLen := tallOf (valid (o.keep (d.forget.closed c) (d.trim g)).2.1) pr
  obtain ⟨_,_,_,_,core,op,gen,_⟩ := d.decompose
  have cl := core.reduced.forget.closed c
  have tr := core.reduced.trim g
  cases core with
  | @lam r _ _ w _ cr gr bd =>
    cases op
    have demand : ∀ ⦃t z j⦄, Closed t → Trim (p+2) t →
        Reduced (p+2) (t::Γ) b z j → Present (witness (p+2) t) →
        Demand (p+2) (p+1) (witness (p+2) t) := by
      intro a b' j c' g' rb pr
      have v' := x.lower g' pr
      have p' := ib v' (List.forall_mem_cons.mpr ⟨c',c⟩)
        (List.forall_mem_cons.mpr ⟨g',g⟩) rb
      exact uses.demand p'.1 v'.valid v'.present (by omega)
    have req : Requires (p+2) (p+1) Γ r := by
      intro i a f c' t'
      have change := properAtom.put (x := i) c' t'
      have w' := bd.replace change
      rw [List.map_cons,envSingle f] at w'
      exact demand (subScope cr change) (subTrim gr change) w'
    obtain ⟨σ,allowed,f,eu,_⟩ := instances cl tr gen o
    have long := req.long cr gr allowed (eu ▸ tall)
    have eq := Grow.equalLength (f.input.aligned long)
    obtain ⟨_,a'⟩ := Tail.openAll o c d
    obtain ⟨_,b'⟩ := Relay.bodyAt a'
    have full : p+2+(p+1) ≤ u0.rightLen :=
      (demand (a'.forget.closed c).1 (a'.trim g).1 b' pr).1
    rw [eu,← eq] at full
    have align : ∀ ⦃t z k⦄, Opens (p+2) y (.arr t z) k → Redirect.Aligned (p-1) r t := by
      intro t z k a
      obtain ⟨τ,af,s,rfl,_⟩ := instances cl tr gen a
      exact req.aligned cr gr af s.input full
    have present := reach cr gr (align o)
    have h0 := x.lower gr present
    obtain ⟨body,control⟩ := ib h0 (List.forall_mem_cons.mpr ⟨cr,c⟩)
      (List.forall_mem_cons.mpr ⟨gr,g⟩) bd
    refine ⟨_,_,.blank (valid gr) present,body,⟨r,cr,gr,rfl,?_⟩,
      fun i v => control i.succ v.next⟩
    intro t z k a
    refine ⟨align a,?_⟩
    have len : p+2 ≤ w.rightLen := body.tall h0.present
    have len' : p+2 ≤ (Ty.arr r w).rightLen := by rw [rightLen]; omega
    have step := after cl tr len' .nil gen
    have cy := d.forget.closed c
    have ty := d.trim g
    have next := after cy ty (Nat.le_trans len' (Nat.le_of_eq step.eq)) a (Closes.nil (Γ := Γ))
    have cmp := (step.trans next).drop 1
    have q := a.keep cy ty
    rwa [arrow cl tr,arrow q.1 q.2] at cmp

end FrontierResearch.JointSupply
