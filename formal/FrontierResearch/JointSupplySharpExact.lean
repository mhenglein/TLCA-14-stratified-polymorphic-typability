import FrontierResearch.JointSupplySharpTypes

namespace FrontierResearch.JointSupply.Sharp
open Term Ty Shell

theorem walkType (v : Deriv n Γ t (arrows w d b)) (h : Γ[i]? = some w) :
    Deriv n Γ (walk t i d) b := by
  induction d generalizing b with
  | zero => exact v
  | succ d ih =>
    rw [arrowsLast] at v
    exact .app (ih v) (.var h)

theorem holdAdd (t : Term) (d k : Nat) :
    hold (d+k) t = hold d (hold k t) := by
  induction d with
  | zero => rw [Nat.zero_add]; rfl
  | succ d ih => rw [Nat.succ_add,hold,hold,ih]

theorem sourceType (d x) (c : Clean (.scope 0) Γ) (e : Γ[2]? = some w) :
    Deriv n Γ (.lam (body d)) (supplier d w (.atom x)) := by
  have cw := c _ (List.mem_of_getElem? e)
  have cd := domainClosed d cw (a := .atom x) True.intro
  let Δ := domain d w (.atom x) :: Γ
  have c' : Clean (.scope 0) Δ := List.forall_mem_cons.mpr ⟨cd,c⟩
  have u : Δ[3]? = some w := e
  have f : Deriv n Δ (walk (.var 0) 3 d)
      (.arr (.arr (.atom x) (tail d w)) (base d w)) :=
    walkType (.var rfl) u
  have z : Deriv n Δ (delay 3 (d+5)) (.arr (.atom x) (tail d w)) := by
    rw [heldName,hold]
    exact .lam True.intro ((typeHold (d+4) (.var u) c' cw).shift c')
  have b := Deriv.app (.app (.app f z) (.var u)) (.var u)
  exact .lam cd (.app (.lam (b.closed c') (.var rfl)) b)

theorem secondInput (d) (c : Clean (.scope 0) Γ) (cw : Closed w)
    (e : Γ[3]? = some (extraTy d w)) :
    Deriv n Γ (delay 3 (d+(d+4))) (domain d w (.arr w w)) := by
  rw [heldName,holdAdd,hold]
  have cf : Closed (.arr (.arr w w) (tail d w)) := ⟨⟨cw,cw⟩,arrowsClosed _ cw cw⟩
  exact typeHold d (.lam cf ((typeHold (d+3) (.var e) c cw).shift c)) c cw

theorem accepted (d : Nat) : Typable (d+4) (original 4 (seeds d) (terms d)) := by
  apply listOf (by omega) (typeSeeds d)
  intro Γ c v
  let w := selector (d+3)
  have X : Γ[0]? = some (.arr (extraTy d w) (base d w)) := v 0 (by decide)
  have Z : Γ[1]? = some (extraTy d w) := v 1 (by decide)
  have W : Γ[2]? = some w := v 2 (by decide)
  have V : Γ[3]? = some (.arr (.arr w w) (tail d w)) := v 3 (by decide)
  obtain ⟨x,f⟩ := pickFresh Γ
  have cw := selectorClosed (d+3)
  have fw := f _ (List.mem_of_getElem? W)
  have g : Deriv (d+4) Γ (.lam (body d)) (general d x w) := .gen f (sourceType d x c W)
  let Δ := general d x w :: Γ
  have cd := g.closed c
  have c' : Clean (.scope 0) Δ := List.forall_mem_cons.mpr ⟨cd,c⟩
  have a : Deriv (d+4) Δ (firstCall d) (domain d w w) :=
    .app (instantiate d x cw fw cw (.var rfl)) (holdName 1 d c' X cw)
  let Θ := domain d w w :: Δ
  have ca := a.closed c'
  have c'' : Clean (.scope 0) Θ := List.forall_mem_cons.mpr ⟨ca,c'⟩
  have z := secondInput (n := d+4) d c'' cw Z
  have p := Deriv.app (instantiate d x cw fw (a := .arr w w) ⟨cw,cw⟩ (.var (i := 1) rfl)) z
  have s : Deriv (d+4) Θ (secondCall d) (base d w) :=
    .app (walkType (d := d) p (i := 4) W) (.var V)
  intro t ht
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact ⟨_,.app (.lam cd (.app (.lam ca s) a)) g⟩
  · exact ⟨_,.app (.var Z) (.var W)⟩

/-- Allowing d delays in the uniform rule at order d+4 would return
a false negative. All other conditions, including d+3 inputs, hold. -/
theorem sharp (d : Nat) :
    Compiled (d+1) 4 (terms d) (graphs d) ∧ Acts 0 (d+3) (inside d) ∧
    Contact.Local.decideTerm (d+4) (original 4 (seeds d) (terms d)) = true ∧
    ¬ test (d+4) (seeds d) (graphs d) :=
  ⟨candidate d,acts d,(Contact.Local.exactDecision (by omega) _).mpr (accepted d),rejects d⟩

end FrontierResearch.JointSupply.Sharp
