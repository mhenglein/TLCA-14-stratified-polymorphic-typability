import FrontierResearch.OpaqueLimit

namespace FrontierResearch.Opaque
open Term

/-- Partial substitution is optional and real. Both one-site
choices and the simultaneous choice exist at the first redex. -/
theorem options (j i k : Nat) :
    SomeUses i (first k) (twice i j) (wrap j (.app (first k) (.var (i+j)))) ∧
    SomeUses i (first k) (twice i j) (wrap j (.app (.var (i+j)) (first k))) ∧
    SomeUses i (first k) (twice i j) (wrap j (.app (first k) (first k))) := by
  induction j generalizing i with
  | zero => exact ⟨.fn .hit,.arg .hit,.both .hit .hit⟩
  | succ j ih =>
    obtain ⟨f,a,v⟩ := ih (i+1)
    rw [show i+(j+1) = i+1+j by omega]
    refine ⟨.under ?_,.under ?_,.under ?_⟩ <;> rw [shift,firstRen] <;> assumption

theorem hit (r : Rule → Prop) (k : Nat) :
    ∃ t, Step true r (witness k) t ∧ partialRoot (witness k) t ∧ Typable 0 t := by
  have e : SomeUses 0 (first k).shift (twice 0 k)
      (wrap k (.app (first k) (.var (0+k)))) := by
    rw [shift,firstRen]; exact (options k 0 k).1
  exact ⟨_,.select rfl e,⟨rfl,e⟩,selective (u := .app (.lam _) _) ⟨rfl,e⟩⟩

/-- A family of ordinary closed patterns outside the uniform bound. -/
def loop (k : Nat) : Rule := ⟨.lam (twice 0 k),first k,witness k⟩

def loops (n : Nat) (p : Rule) := ∃ k, n ≤ k+1 ∧ p = loop k

theorem loopWidth (k : Nat) : (loop k).width = k+1 := by
  simp [Rule.width,loop,extent,first,twoLinks,oneLink]

theorem unbounded (n m : Nat) : ¬ Bounded (loops n) m := by
  intro h
  have a := h (loop (max m n)) ⟨_,by omega,rfl⟩
  rw [loopWidth] at a
  omega

theorem never (p : Step copy r t t) : ¬ Stops copy r t := by
  intro s
  induction s with
  | intro t _ ih => exact ih _ p p

theorem outside (le : n ≤ k+1) (copy : Bool) :
    ¬ Typable n (witness k) ∧ ¬ Stops copy (loops n) (witness k) := by
  refine ⟨bad le,never ?_⟩
  have p := Step.applyRule (copy := copy) (rules := loops n)
    (f := .lam (twice 0 k)) (a := first k) (u := witness k) ⟨k,le,rfl⟩ Term.var
  change Step copy (loops n) ((witness k).subst Term.var) _ at p
  rwa [(closed k).keepSub (by simp)] at p

theorem positive (copy : Bool) (n : Nat) :
    Typable n ident ∧ Stops copy (loops n) ident := by
  refine ⟨projection n 0,Acc.intro _ ?_⟩
  intro u s
  exact (noProjection (k := 0) s).elim

/-- Even with selective steps the ordinary identity redex terminates.
Its only alternative replaces the sole use before contracting. -/
theorem ordinary (copy : Bool) (n : Nat) :
    Typable n (.app ident ident) ∧ Stops copy (fun _ => False) (.app ident ident) := by
  have h : Stops copy (fun _ => False) ident :=
    Acc.intro _ (fun _ p => (noProjection (k := 0) p).elim)
  have c : Stops copy (fun _ => False) (.app (.lam ident) ident) := by
    refine Acc.intro _ ?_
    intro u p
    rcases split p with ⟨_,e,rfl⟩ | ⟨_,_,e,q,rfl⟩ | ⟨_,q,rfl⟩ |
      ⟨_,q,_⟩ | ⟨_,_,_,_,f,_⟩
    · cases e; exact h
    · cases e
      cases q with
      | under w => cases w
    · cases q with
      | under q => exact (noProjection (k := 0) q).elim
    · exact (noProjection (k := 0) q).elim
    · exact f.elim
  refine ⟨redex n,Acc.intro _ ?_⟩
  intro u p
  rcases split p with ⟨_,e,rfl⟩ | ⟨_,_,e,q,rfl⟩ | ⟨_,q,rfl⟩ |
    ⟨_,q,_⟩ | ⟨_,_,_,_,f,_⟩
  · cases e; exact h
  · cases e; cases q; exact c
  · exact (noProjection (k := 0) q).elim
  · exact (noProjection (k := 0) q).elim
  · exact f.elim

theorem negative (copy : Bool) (r : Rule → Prop) :
    ¬ Stops copy r (.app dup dup) :=
  never (Step.beta (b := .app (.var 0) (.var 0)) (a := dup))

end FrontierResearch.Opaque
