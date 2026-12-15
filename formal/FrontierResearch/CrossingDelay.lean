import FrontierResearch.OverlayGraph
import FrontierResearch.TransferBoundMask

namespace FrontierResearch.Crossing
open Term Ty Only Relay Switch Overlay Hide

/-- G_s = λf.λx.f x I ... I, with s trailing identities. -/
def loopBody (s : Nat) := Term.lam (trail s (.app (.var 1) (.var 0)))
def restoreId (s : Nat) := Term.lam (loopBody s)
def twice (s : Nat) (u : Term) := Term.app dup (.app (restoreId s) u)

theorem accepts (pos : 2 ≤ n) (s : Nat) :
    Deriv n [] (twice s (first s)) polyId := by
  let a := Ty.atom 0
  have p := monoFirst (n := n) s (Γ := []) (by simp [Clean]) (a := a) True.intro
  have cl := p.closed (by simp [Clean])
  refine .app (TransferBound.db pos) ?_
  apply Deriv.gen (x := 0) (a := .arr a a) (by simp [Clean])
  exact .app (.lam cl (.lam True.intro
    (trailType pos s True.intro (.app (.var rfl) (.var rfl))))) p

theorem copyTrail (s : Nat) (h : Overlap.Copy r v t u) :
    Overlap.Copy r v (trail s t) (trail s u) := by
  induction s generalizing t u with
  | zero => exact h
  | succ _ ih => exact ih (.fn h)

theorem findTrail (s : Nat) (h : Overlap.Find v t) :
    Overlap.Find v (trail s t) := by
  induction s generalizing t with
  | zero => exact h
  | succ _ ih => exact ih (.fn h)

/-- Each iteration adds an abstraction at exactly the same type. -/
theorem grow (c : Ready n Γ) (p : Deriv n Γ (first s) b) (l : Locked n b)
    (m : Trim n b.input) (z : Deriv n (b::Γ) (loopBody s) b.input)
    (d : Deriv n Γ w b.input) : Deriv n Γ w.discard b.input := by
  have cp := List.forall_mem_cons.mpr ⟨p.closed c.clean,c.clean⟩
  have r := Overlap.copyAt (.under (copyTrail s .here)) z cp rfl l (d.shift c.clean)
  have v := r.plug p c.clean
  have e : w.shift.shift.subst (liftTerms (single (first s))) = w.shift := by
    rw [show w.shift.shift = w.shift.ren Nat.succ from rfl,
      renSub _ (τ := single (first s)) (π := Nat.succ) (fun _ => rfl),eraseArgument]
  rw [subst,trailSub,subst,subst,e] at v
  change Deriv n Γ (.lam (trail s (.app (first s).shift w.shift))) _ at v
  rw [shift,firstRen] at v
  exact run c m v (deliver s w.shift).lam

theorem impossible (c : Ready n Γ) (p : Deriv n Γ (first s) b) (l : Locked n b)
    (m : Trim n b.input) (z : Deriv n (b::Γ) (loopBody s) b.input) : False := by
  have many (i : Nat) : ∃ w, Deriv n Γ w b.input ∧ i ≤ arity w := by
    induction i with
    | zero => exact ⟨_,z.plug p c.clean,Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨w,d,r⟩ := ih
      exact ⟨_,grow c p l m z d,by simp only [arity,shift,arityRen]; omega⟩
  obtain ⟨w,d,r⟩ := many (b.input.rightLen+1)
  exact Nat.not_succ_le_self _ (Nat.le_trans r (Grow.exposed (.refl w) d c.clean))

theorem expose (s : Nat) :
    Run (twice s (.var 0)) (trail s (.app (.var 0) (loopBody s))) := by
  have a : Run (.app (restoreId s) (.var 0)) (loopBody s) := by
    have e := Beta.root (b := loopBody s) (u := .var 0)
    rw [loopBody,subst,trailSub] at e
    exact .one e
  have d : Run (.app dup (loopBody s)) (.app (loopBody s) (loopBody s)) := .one .root
  have b := Beta.root (b := trail s (.app (.var 1) (.var 0))) (u := loopBody s)
  rw [trailSub] at b
  exact a.arg.trans (d.trans (.one b))

theorem reject (lo : n ≤ s+1) :
    ¬ Typable n (.app (.lam (twice s (.var 0))) (first s)) := by
  rintro ⟨Γ,a,g,d⟩
  obtain ⟨_,w⟩ := normalize d g
  have c := ready n g
  obtain ⟨_,_,_,_,core,_⟩ := w.decompose
  cases core with
  | app f p =>
    obtain ⟨_,b⟩ := bodyAt f
    have next := c.cons (p.forget.closed c.clean) (p.trim c.trim)
    have l := (firstLocked p.forget c.clean lo).2
    obtain ⟨_,z⟩ := expose s
    obtain ⟨_,t⟩ := Overlap.run next.clean next.trim b z
    obtain ⟨_,y⟩ := Overlap.shared (findTrail s .here) t next.clean rfl l
    exact impossible c p.forget l (trimInput (p.trim c.trim)) y.forget

end FrontierResearch.Crossing
