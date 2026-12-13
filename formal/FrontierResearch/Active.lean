import FrontierResearch.Passive

namespace FrontierResearch
open Ty Term

/-- The designated slot is never the operator of an application. -/
def Quiet (i : Nat) : Term → Prop
  | .var _ => True
  | .lam t => Quiet (i+1) t
  | .app f a => f ≠ .var i ∧ Quiet i f ∧ Quiet i a

def LeafAt (x : Nat) : Ty → Prop
  | .atom y => x = y
  | .all a => LeafAt x a
  | _ => False

theorem shallow (p : depth x a ≠ 0) (l : depth x a ≤ 1) : LeafAt x a := by
  induction a with
  | atom => simpa [depth,LeafAt] using p
  | ref => exact (p rfl).elim
  | all _ h => exact h p l
  | arr =>
    simp only [depth,forkCost] at p l
    split at p <;> split at l <;> omega

theorem LeafAt.blocks (p : LeafAt x a) (f : a.ok (.fresh y)) : x ≠ y := by
  induction a with
  | atom => simp [LeafAt] at p; subst x; exact Ne.symm f
  | all _ h => exact h p f
  | arr | ref => contradiction

theorem LeafAt.close (p : LeafAt x a) (f : x ≠ y) : LeafAt x (a.close y d) := by
  induction a generalizing d with
  | atom => simp [LeafAt] at p; subst x; simp [Ty.close,LeafAt,Ne.symm f]
  | all _ h => exact h p
  | arr | ref => contradiction

theorem LeafAt.opened (p : LeafAt x a) : LeafAt x (openAt u d a) := by
  induction a generalizing d with
  | atom => exact p
  | all _ h => exact h p
  | arr | ref => contradiction

theorem LeafAt.variable (p : LeafAt x a) (e : Γ[i]? = some a)
    (h : Deriv n Γ (.var i) b) : LeafAt x b := by
  generalize eq : Term.var i = t at h
  induction h with
  | var v => cases eq; rw [e] at v; cases v; exact p
  | lam | app => cases eq
  | gen fresh _ h => exact (h e eq).close (p.blocks (fresh a (List.mem_of_getElem? e)))
  | @inst _ _ b _ _ _ _ h => exact LeafAt.opened (a := b) (h e eq)

theorem LeafAt.quiet (p : LeafAt x a) (e : Γ[i]? = some a)
    (h : Deriv n Γ t b) : Quiet i t := by
  induction h generalizing i with
  | var => trivial
  | lam _ _ h => exact h (i := i+1) e
  | app f _ l r =>
    refine ⟨?_,l e,r e⟩
    intro eq
    rw [eq] at f
    exact p.variable e f
  | gen _ _ h | inst _ _ _ h => exact h e

/-- A call in the body protects every atom of the first domain
against an opening of level at most two. -/
theorem callLocked (s : ¬ Quiet 0 t) (h : Deriv 2 Γ (.lam t) b)
    (c : Clean (.scope 0) Γ) : Returns 2 b ∧ Locked 2 b := by
  generalize eq : Term.lam t = u at h
  induction h with
  | var | app => cases eq
  | @lam a _ _ _ _ d =>
    cases eq
    refine ⟨fun x hx => ?_,True.intro⟩
    have gt : 1 < a.depth x := by
      apply Nat.lt_of_not_ge
      intro e
      exact s ((shallow (a := a) hx e).quiet rfl d)
    simp only [depth,forkCost]
    split <;> omega
  | gen _ sub h =>
    obtain ⟨r,l⟩ := h c eq
    exact r.gen l (sub.closed c) (Nat.le_refl _)
  | inst _ le cl h =>
    obtain ⟨r,l⟩ := h c eq
    exact r.inst l le cl

theorem callsExcluded (s : SelfCall 0 m) (p : Typable 2 (.app (.lam m) (.lam t))) :
    Quiet 0 t := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨Γ,_,c,h⟩ := p
  obtain ⟨_,_,f,u⟩ := appParts h
  exact s.demands f c (callLocked bad u c).2

theorem Final.app (l : Final f) (r : Final a) (z : arity f = 0) :
    Final (.app f a) := by
  intro p v s
  cases s with
  | root => simp [arity] at z
  | fn h => exact l h
  | arg h => exact r h

theorem Final.renamed (h : Final t) (ρ : Nat → Nat) : Final (t.ren ρ) := by
  induction t generalizing ρ with
  | var => exact .var
  | lam _ l => exact (l (fun _ _ s => h (.body s)) _).lam
  | app _ _ l r =>
    exact (l (fun _ _ s => h (.fn s)) ρ).app (r (fun _ _ s => h (.arg s)) ρ)
      ((arityRen _ _).trans (noHeadLambda h))

theorem Quiet.noRedex (q : Quiet i t) (h : Final t) (v : ∀ j, Final (σ j))
    (e : ∀ j, j ≠ i → arity (σ j) = 0) : Final (t.subst σ) := by
  induction t generalizing i σ with
  | var => exact v _
  | lam t l =>
    apply Final.lam
    apply l (i := i+1) q (fun _ _ s => h (.body s))
    · intro j
      cases j with
      | zero => exact .var
      | succ j => exact (v j).renamed _
    · intro j ne
      cases j with
      | zero => rfl
      | succ j => rw [liftTerms,shift,arityRen]; exact e j (by omega)
  | app f a l r =>
    apply Final.app (l q.2.1 (fun _ _ s => h (.fn s)) v e)
      (r q.2.2 (fun _ _ s => h (.arg s)) v e)
    have z := noHeadLambda h
    cases f with
    | var j => exact e j (fun eq => q.1 (congrArg Term.var eq))
    | lam _ => simp [arity] at z
    | app => rfl

/-- For every normal function, one root contraction and the two
arities decide whether sharing by D is admissible at order two. -/
theorem normalTwo (h : Final (.lam t)) :
    Typable 2 (.app dup (.lam t)) ↔
      ∃ z, Beta (.app (.lam t) (.lam t)) [] z ∧ Final z ∧ twoCost (.lam t) z ≤ 2 := by
  constructor
  · intro p
    have q := callsExcluded .here p
    have step : Beta (.app (.lam t) (.lam t)) [] (t.subst (single (.lam t))) := .root
    have z : Final (t.subst (single (.lam t))) := by
      apply q.noRedex (fun _ _ s => h (.body s))
      · intro j
        cases j with
        | zero => exact h
        | succ => exact .var
      · intro j ne
        cases j with
        | zero => contradiction
        | succ => rfl
    exact ⟨_,step,z,(twoStepOrder step z _).mp p⟩
  · rintro ⟨_,step,z,le⟩
    exact (twoStepOrder step z _).mpr le

/-- Eta expansion of I. The call to the input creates one more redex. -/
def etaI : Term := .lam (.lam (.app (.var 1) (.var 0)))

def twice (a : Ty) := Ty.arr a a

theorem etaOrder (n : Nat) : Typable n (.app dup etaI) ↔ 3 ≤ n := by
  constructor
  · intro h
    by_cases le : 2 < n
    · exact le
    have q := callsExcluded .here (monotone (Nat.le_of_not_gt le) h)
    exact (q.1 rfl).elim
  · intro le
    apply monotone le
    let S := Ty.all (twice (twice (.ref 0)))
    have e : Deriv 3 [] etaI S := by
      have d : Deriv 3 [] etaI (twice (twice (.atom 0))) :=
        .lam ⟨True.intro,True.intro⟩ (.lam True.intro (.app (.var rfl) (.var rfl)))
      exact Deriv.gen (x := 0) (by simp [Clean]) d
    have x : Deriv 3 [S] (.var 0) S := .var rfl
    have g : (twice (twice (.ref 0))).level 0 ≤ 3 := by decide
    have l := Deriv.inst (u := twice (.atom 0)) x g ⟨True.intro,True.intro⟩
    have r := Deriv.inst (u := .atom 0) x g True.intro
    have c := e.closed (by simp [Clean])
    have p : Deriv 3 [S] (.app (.var 0) (.var 0)) (twice (twice (.atom 0))) :=
      Deriv.app (a := twice (twice (.atom 0))) l r
    exact ⟨[],_,by simp [Clean],.app (.lam c p) e⟩

theorem etaRun : Beta (.app etaI etaI) [] (.lam (.app etaI (.var 0))) ∧
    Beta (.lam (.app etaI (.var 0))) [.body] etaI ∧ Final etaI :=
  ⟨.root,.body .root, (Final.app .var .var rfl).lam.lam⟩

end FrontierResearch
