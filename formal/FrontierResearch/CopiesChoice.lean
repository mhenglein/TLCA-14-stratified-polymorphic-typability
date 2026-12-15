import FrontierResearch.CopiesTip

namespace FrontierResearch.Copies
open Ty Term Overlay

/-- On a sufficiently long right branch no use of a variable can
change that branch's length, even by re-generalizing and opening. -/
theorem longVar (d : Deriv n Γ (.var i) b) (e : Γ[i]? = some a) (l : n ≤ a.rightLen) :
    b.rightLen = a.rightLen := by
  generalize h : Term.var i = t at d
  induction d with
  | var f => cases h; rw [e] at f; cases f; rfl
  | lam | app => cases h
  | gen _ _ ih => rw [rightLen,lenClose]; exact ih e h
  | @inst _ _ s u _ cost _ ih =>
    have g : s.rightLen = a.rightLen := ih e h
    exact (deepEnd s (Nat.le_trans cost (by omega))).trans g

theorem longDelay (d : Deriv n Γ (.lam (.var (i+1))) b) (e : Γ[i]? = some a)
    (l : n ≤ a.rightLen) : b.rightLen = a.rightLen + 1 := by
  generalize h : Term.lam (.var (i+1)) = t at d
  induction d with
  | var | app => cases h
  | lam _ w => cases h; exact congrArg Nat.succ (longVar w (by exact e) l)
  | gen _ _ ih => rw [rightLen,lenClose]; exact ih e h
  | @inst _ _ s u _ cost _ ih =>
    have g : s.rightLen = a.rightLen+1 := ih e h
    exact (deepEnd s (Nat.le_trans cost (by omega))).trans g

theorem readLam (p : Reduced n Γ (.lam v) t q) :
    ∃ a b j r, Closed a ∧ Trim n a ∧ Closes n Γ (.arr a b) t j ∧ Reduced n (a::Γ) v b r := by
  obtain ⟨_,_,_,_,k,o,g,_⟩ := p.decompose
  cases k with
  | lam c m d => cases o; exact ⟨_,_,_,_,c,m,g,d⟩

theorem idLength (d : Reduced n Γ ident a q) (l : n ≤ a.input.rightLen) :
    a.rightLen = a.input.rightLen + 1 := by
  obtain ⟨v,r,_,_,_,_,g,h⟩ := readLam d
  obtain ⟨f,j,_⟩ := closedHead g
  have z := longVar h.forget (a := v) rfl (j ▸ l)
  omega

/-- One common call instance accepts the identity. Its parameter
itself accepts a term of prescribed result length. -/
def Measure (n : Nat) (t : Ty) (h : Nat) : Prop :=
  ∃ a b j Γ q v w k, Opens n t (.arr a b) j ∧ Reduced n Γ ident a q ∧
    Opens n a (.arr v w) k ∧ v.rightLen = h

/-- These are implications drawn from the untyped tests. No exclusivity
of quantifier choices elsewhere in either type is required. -/
structure Choice (t : Ty) : Prop where
  head : 0 < t.rightLen
  domain : 0 < t.input.rightLen
  vary : ¬ Moves t.input → Moves t

theorem measureLength (p : 0 < t.rightLen) (r : 0 < t.input.rightLen) (h : n ≤ k)
    (m : Measure n t k) (x : ¬ Moves t.input) (y : ¬ Moves t) :
    t.input.rightLen = k+1 := by
  obtain ⟨a,b,j,Γ,q,v,w,_,o,i,f,e⟩ := m
  obtain ⟨u,g⟩ := preserved o p r
  have ne : ¬ Moves a := mt g.mp x
  have z : v.rightLen = a.input.rightLen := (still f u ne).1
  have l : a.rightLen = t.input.rightLen := (still o p y).1
  have f' := idLength i (by omega)
  omega

/-- The two lengths force a choice of scope, with no supposition on
the shape of the types originally assigned to the check. -/
theorem dichotomy (g : Closes n Γ (.arr a b) t j) (c : Closed a)
    (z : Opens n a (.arr v w) k) (l : n ≤ h)
    (u : Measure n t h) (r : Measure n t (h+1)) : Choice t := by
  obtain ⟨e,f,_⟩ := closedHead g
  have p : 0 < t.rightLen := by omega
  have q : 0 < t.input.rightLen := by
    apply Classical.byContradiction
    intro bad
    have fail := noRoom (by omega) c z
    obtain ⟨d,_,_,_,_,_,_,_,o,i,_⟩ := u
    obtain ⟨_,_,_,_,_,_,gc,_⟩ := readLam i
    have len := (closedHead gc).1
    have k := openedInside o (closedInside g fail).1 p
    omega
  refine ⟨p,q,fun y => Classical.byContradiction fun x => ?_⟩
  have l₁ := measureLength p q l u y x
  have l₂ := measureLength p q (Nat.le_succ_of_le l) r y x
  omega

end FrontierResearch.Copies
