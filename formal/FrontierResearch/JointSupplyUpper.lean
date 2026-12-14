import FrontierResearch.JointSupplyLower

namespace FrontierResearch.JointSupply
open Term Ty MixedLower MixedBuild

def Upper (p : Nat) (s : Modes m) (t : Term) (e : Expr m) :=
  ∀ ⦃Γ a b⦄, Env (p+2) (To p) s Γ a → Clean (.scope 0) Γ →
    Read (p+2) a e b → Deriv (p+2) Γ t (model p b)

theorem Compile.upper (w : Compile p s t e) : Upper p s t e := by
  induction w with
  | slot u =>
    intro Γ a b x c v
    obtain ⟨y,h,l⟩ := x.value u
    cases v with
    | slot g r =>
      apply useLink (x.valid _) g r
      exact .var (h.trans (congrArg some l))
  | later _ ih =>
    intro Γ a b x c v
    cases v with
    | later g r l =>
      have y := r.tall x.present
      have z := l.eq
      simp only [Series.drop] at z
      apply introduce (by rw [height]; omega)
      intro _
      rw [MixedBuild.shift]
      exact useLink r.valid (dropValid g _) l ((ih x c r).shift c)
  | join _ _ left right =>
    intro Γ a b x c v
    cases v with
    | @join _ _ _ _ u _ y g df dt e q =>
      have z := df.tall x.present
      apply useLink (dropValid df.valid 1) g e
      rw [← MixedBuild.shift]
      apply eliminate (by rw [height]; omega) (closedModel p y) (left x c df)
      by_cases hs : ∃ k, u.hit 0 k
      · obtain ⟨k,d⟩ := hs
        obtain ⟨m,l⟩ := q k d
        rw [copy p df.valid d m,Nat.zero_add]
        exact useLink dt.valid (dropValid df.valid _) l (right x c dt)
      · rw [empty _ _ hs]
        exact right x c dt
  | bind _ _ left right =>
    intro Γ a b x c v
    cases v with
    | bind g arg body l =>
      have d := left x c arg
      have cl := d.closed c
      have z := right (x.upper arg.valid (arg.present x.present))
        (List.forall_mem_cons.mpr ⟨cl,c⟩) body
      exact useLink body.valid g l (.app (.lam cl z) d)
  | @call _ _ _ _ _ _ i w _ root ih =>
    intro Γ a b x c v
    obtain ⟨_,e,y⟩ := x.function w
    obtain ⟨u,g,l,rfl⟩ := y
    cases v with
    | bind vb arg body e' =>
      obtain ⟨r,_⟩ := root.principal arg x.valid
      have d := ih x c (r.change l g)
      cases body with
      | slot _ z =>
        rw [pushSucc] at z
        exact useLink (x.valid i) vb (z.trans e') (.app (.var e) d)
  | @fn _ _ _ _ i d _ _ _ _ _ _ _ oa _ _ _ _ _ _ ib it =>
    intro Γ a b x c v
    cases v with
    | bind vb arg body e =>
      have temp := arg.present x.present
      cases arg with
      | @bind _ _ _ _ u _ _ g input out l =>
        have z := out.change l g
        have r := ib (x.upper input.valid (input.present x.present))
          (List.forall_mem_cons.mpr ⟨closedModel p u,c⟩) z
        have supplier := Deriv.lam (closedModel p u) r
        have h := x.extendAt (t := .head i d) (y := _) g temp
          ⟨u,input.valid,(oa.principal input x.valid).2,rfl⟩
        have cl := supplier.closed c
        have k := it h (List.forall_mem_cons.mpr ⟨cl,c⟩) body
        exact useLink body.valid vb e (.app (.lam cl k) supplier)

  | @use _ j _ _ _ i w _ _ ih =>
    intro Γ a b x c v
    obtain ⟨_,e,y⟩ := x.input w
    cases v with
    | check g arg l z =>
      have d := ih x c (arg.change l (x.valid i))
      exact useLink (x.valid j) g z (.app (.var (e.trans (congrArg some y))) d)
  | @shared _ _ _ _ _ _ t _ _ _ _ _ _ _ _ ib it =>
    intro Γ a b x c v
    cases v with
    | bind vb arg rest e =>
      cases rest with
      | bind _ out body l =>
        have dx := x.upper arg.valid (arg.present x.present)
        have r := ib dx (List.forall_mem_cons.mpr ⟨closedModel ..,c⟩) out
        have supplier := Deriv.lam (closedModel ..) r
        have h := x.pair (u := .atom 0) (y := .arr _ _) arg.valid (arg.present x.present)
          out.valid (out.present dx.present) rfl True.intro
        have cl := supplier.closed c
        have c' := List.forall_mem_cons.mpr ⟨cl,c⟩
        have k := it h (List.forall_mem_cons.mpr ⟨True.intro,c'⟩) body
        have un := Distribute.restrict (t := t) (ρ := Nat.succ) (Δ := _ :: Γ) k
          (fun _ _ u => u) (fun _ m => List.mem_cons_of_mem _ m)
        exact useLink body.valid vb (l.trans e) (.app (.lam cl un) supplier)

end FrontierResearch.JointSupply
