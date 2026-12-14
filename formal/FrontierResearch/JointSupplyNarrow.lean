import FrontierResearch.JointSupplyRigid

namespace FrontierResearch.JointSupply
open Ty Redirect MixedLower

theorem sameZero (h : Aligned 0 a b) : a = b := by cases h; rfl

theorem Fixes.one (f : Fixes 1 σ a) (t : Trim n a) :
    a.sub σ = a ∨ ∃ x, a = .atom x ∧ σ x ≠ .atom x := by
  induction a with
  | atom i =>
    by_cases z : σ i = .atom i
    · exact .inl z
    · exact .inr ⟨i,rfl,z⟩
  | ref => exact .inl rfl
  | arr => exact .inl (by rw [sub,f.input.all,f.output.all])
  | all _ ih =>
    rcases ih f t.2 with e|⟨_,rfl,_⟩
    · exact .inl (congrArg Ty.all e)
    · exact (Nat.lt_irrefl _ t.1.1).elim

/-- One step earlier than alignment, a varying domain must be a bare
free atom. A surrounding universal binder there would be vacuous. -/
theorem Fixes.narrow (f : Fixes (d+2) σ a) (t : Trim n a)
    (l : d+2 ≤ a.rightLen) :
    Aligned d a (a.sub σ) ∨ ∃ x, AtDomain (.atom x) d a ∧ σ x ≠ .atom x := by
  induction a generalizing d with
  | atom | ref => cases l
  | arr a b _ ih =>
    cases d with
    | zero =>
      have z := sameZero (f.output.aligned (p := 0) (Nat.le_of_succ_le_succ l))
      rcases f.input.one t.1 with e|⟨x,rfl,w⟩
      · rw [sub,e,← z]
        exact .inl .done
      · exact .inr ⟨_,.first,w⟩
    | succ d =>
      rcases ih f.output t.2 (Nat.le_of_succ_le_succ l) with e|⟨_,z,w⟩
      · exact .inl (.arr e)
      · exact .inr ⟨_,.next z,w⟩
  | all a ih =>
    rcases ih f t.2 l with e|⟨_,z,w⟩
    · cases d with
      | zero =>
        rw [sub,← sameZero e]
        exact .inl .done
      | succ d => exact .inl (.all e)
    · exact .inr ⟨_,.all z,w⟩

def padLeaf : Nat → Ty
  | 0 => bottom
  | n+1 => .arr bottom (padLeaf n)

theorem padInfo (pos : 1 ≤ n) (j : Nat) :
    Closed (padLeaf j) ∧ Trim n (padLeaf j) ∧ (padLeaf j).rightLen = j := by
  have c : Closed bottom := Nat.zero_lt_one
  have t : Trim n bottom := ⟨⟨Nat.zero_lt_one,pos⟩,True.intro⟩
  induction j with
  | zero => exact ⟨c,t,rfl⟩
  | succ j ih => exact ⟨⟨c,ih.1⟩,⟨t,ih.2.1⟩,congrArg Nat.succ ih.2.2⟩

theorem lastDomain (z : ends x a) (s : σ x = padLeaf (j+1)) :
    AtDomain bottom a.rightLen (a.sub σ) := by
  induction a with
  | atom i =>
    change x=i at z
    subst i
    rw [sub,s]
    exact .first
  | ref => contradiction
  | arr _ _ _ ih => exact .next (ih z)
  | all _ ih => exact .all (ih z)

theorem AtDomain.change (z : AtDomain (.atom x) d a) (s : σ x = bottom) :
    AtDomain bottom d (a.sub σ) := by
  induction z with
  | first =>
    rw [sub,sub,s]
    exact .first
  | next _ ih => exact .next ih
  | all _ ih => exact .all ih

theorem atLeast (a : Ty) (σ : Nat → Ty) : a.rightLen ≤ (a.sub σ).rightLen := by
  induction a with
  | atom | ref => exact Nat.zero_le _
  | arr _ _ _ ih => exact Nat.succ_le_succ ih
  | all _ ih => exact ih

/-- The body imposes the stated requirement after any substitution at
a name fresh for the environment, provided the new value has a mark. -/
def Requires (n j : Nat) (Γ : List Ty) (a : Ty) :=
  ∀ ⦃x b⦄, Clean (.fresh x) Γ → Closed b → Trim n b →
    let s := witness n (a.sub (put atom x b))
    Present s → Demand n j s

theorem Requires.long (c : Closed a) (t : Trim (p+2) a)
    (h : Requires (p+2) (p+1) Γ a) (w : Allowed Γ σ)
    (l : p+2 ≤ (a.sub σ).rightLen) : p+1 ≤ a.rightLen := by
  rcases terminal c with e|⟨x,e⟩
  · rw [Tail.localLength e] at l
    omega
  by_cases eq : σ x = .atom x
  · rw [Tail.freeLength e,eq,show (Ty.atom x).rightLen = 0 from rfl] at l
    omega
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨cb,tb,len⟩ := padInfo (show 1 ≤ p+2 by omega) (p+2)
  have r := properAtom.put (x := x) cb tb
  have s : put atom x (padLeaf (p+2)) x = padLeaf (p+2) := by simp [put]
  exact blocked (by omega) (subScope c r) (subTrim t r) (h (w x eq) cb tb)
    (lastDomain e s) lt (by rw [Tail.freeLength e,s,len]; exact Nat.le_refl _)

theorem Requires.aligned (c : Closed a) (t : Trim (p+2) a)
    (h : Requires (p+2) (p+1) Γ a) (w : Allowed Γ σ) (f : Fixes (p+1) σ a)
    (l : p+2+(p+1) ≤ a.rightLen) : Aligned (p-1) a (a.sub σ) := by
  cases p with
  | zero => exact f.aligned (by omega)
  | succ p =>
    rcases f.narrow t (by omega) with u|⟨x,z,e⟩
    · exact u
    have pos : 1 ≤ p+1+2 := by omega
    have cb : Closed bottom := Nat.zero_lt_one
    have tb : Trim (p+1+2) bottom := ⟨⟨Nat.zero_lt_one,pos⟩,True.intro⟩
    have r := properAtom.put (x := x) cb tb
    exact (blocked pos (subScope c r) (subTrim t r) (h (w x e) cb tb)
      (z.change (by simp [put])) (by omega) (Nat.le_trans (by omega) (atLeast _ _))).elim

end FrontierResearch.JointSupply
