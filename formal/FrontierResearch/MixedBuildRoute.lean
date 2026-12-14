import FrontierResearch.MixedBuildUse

namespace FrontierResearch.MixedBuild
open Ty SpineBound MixedLower

inductive Action where
  | free | short | copy (k : Nat)
  deriving DecidableEq

open scoped Classical in
noncomputable def action (a : Series) (d : Nat) : Action :=
  if h : ∃ k, a.hit d k then (if a.long d then .copy h.choose else .short)
  else .free

theorem actionEmpty (a : Series) (e : ¬ ∃ k, a.hit d k) : action a d = .free := by
  simp [action,e]

open scoped Classical in
theorem actionAt (g : Valid n a) (h : a.hit d k) :
    action a d = if a.long d then .copy k else .short := by
  classical
  have v : ∃ j, a.hit d j := ⟨k,h⟩
  rw [action,dif_pos v]
  split
  · exact congrArg Action.copy (g.same _ _ _ v.choose_spec h (by assumption))
  · rfl

theorem actionSame (g : Valid n a) (t : Valid n b) (l : Link n a b)
    (h : a.hit d k) : action a d = action b d := by
  classical
  rw [actionAt g h,actionAt t (l.send _ _ h)]
  simp [l.keep _ _ h]

theorem actionLate (g : Valid n a) (t : Valid n b) (l : Link n a b) (u : n ≤ d+1) :
    action a d = action b d := by
  by_cases h : ∃ j, b.hit d j
  · obtain ⟨j,h⟩ := h
    exact actionSame g t l (l.back d j u h)
  · rw [actionEmpty _ h,actionEmpty _ (by rintro ⟨j,z⟩; exact h ⟨j,l.send d j z⟩)]

def later (f : Nat → Action) (r : Nat) := fun i => f (r+i)

theorem laterTwice (f : Nat → Action) (d i : Nat) :
    later (later f d) i = later f (d+i) := by
  funext k
  simp [later,Nat.add_assoc]

def make (p h : Nat) (f : Nat → Action) : Row :=
  ⟨h,fun i => if i < h then
    match f i with
    | .free => none
    | .short => some ⟨bottom,Nat.zero_lt_one⟩
    | .copy k =>
      let suffix := make p (h-(i+(k+1))) (later f (i+(k+1)))
      some ⟨form p suffix,valid p suffix⟩
    else none⟩
termination_by h
decreasing_by omega

noncomputable def row (p : Nat) (a : Series) : Row := make p a.height (action a)

theorem height (p) (a : Series) : (row p a).height = a.height := by
  rw [row,make]

theorem makeDrop (p h : Nat) (f : Nat → Action) (d) :
    (make p h f).drop d = make p (h-d) (later f d) := by
  refine Row.eqOf (by rw [make, make.eq_def p (h-d)]; rfl) ?_
  intro i
  rw [make,make.eq_def p (h-d)]
  by_cases e : d+i < h
  · simp only [Row.drop,if_pos e,if_pos (by omega : i < h-d),laterTwice,later,Nat.sub_sub,Nat.add_assoc]
  · simp only [Row.drop,if_neg e,if_neg (by omega : ¬ i < h-d)]

theorem shift (p) (a : Series) (d) :
    (row p a).drop d = row p (a.drop d) :=
  makeDrop ..
