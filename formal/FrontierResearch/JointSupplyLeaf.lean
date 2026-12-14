import FrontierResearch.JointSupplyDemand

namespace FrontierResearch.JointSupply
open Term Ty Shell MixedLower

/-- Identify one domain, ignoring quantifiers on the right path.
The two instances we use have a free atom or the type ∀α.α there. -/
inductive AtDomain (u : Ty) : Nat → Ty → Prop where
  | first : AtDomain u 0 (.arr u b)
  | next : AtDomain u d b → AtDomain u (d+1) (.arr a b)
  | all : AtDomain u d b → AtDomain u d (.all b)

theorem AtDomain.short (e : AtDomain bottom d a) :
    (MixedLock.field d a).rightLen = 0 := by
  induction e with
  | first => rfl
  | next _ ih | all _ ih => exact ih

theorem AtDomain.afterOpen (e : AtDomain bottom d a) (t : Ty) (i) :
    AtDomain bottom d (openAt t i a) := by
  induction e generalizing i with
  | first =>
    rw [openAt,(unchanged (weaken (a := bottom) (d := 0) Nat.zero_lt_one (Nat.zero_le _))).1]
    exact .first
  | next _ ih => exact .next (ih i)
  | all _ ih => exact .all (ih _)

theorem AtDomain.afterMany (e : AtDomain bottom d a) (o : Opens n a b j) :
    AtDomain bottom d b := by
  induction o with
  | nil => exact e
  | step _ _ _ _ ih =>
    cases e with
    | all f => exact ih (f.afterOpen ..)

theorem openedLength (o : Opens n a b j) : a.rightLen ≤ b.rightLen := by
  induction o with
  | nil => exact Nat.le_refl _
  | @step _ a _ _ _ _ _ _ ih => exact Nat.le_trans (lenOpen a) ih

theorem returnLeaf (pos : 1 ≤ n) (c : Closed a) (t : Trim n a) (l : k ≤ a.rightLen)
    (v : Γ[i]? = some bottom) : Deriv n Γ (delay i k) a := by
  induction k generalizing a Γ i with
  | zero => exact fromLeaf (.var v) pos c
  | succ k ih =>
    obtain ⟨r,h,o,g⟩ := Fixed.restore Γ t c
    apply Redirect.finish g
    have len := Nat.le_trans l (openedLength o)
    obtain ⟨cr,tr⟩ := o.keep c t
    cases r with
    | atom | ref => cases len
    | all => cases h
    | arr x y =>
      exact .lam cr.1 (ih cr.2 tr.2 (Nat.le_of_succ_le_succ len) (i := i+1) v)

/-- A bottom domain with enough room accepts the corresponding delayed
projection. No prefix of quantifiers has to be discarded. -/
theorem leafMark (pos : 1 ≤ n) (c : Closed a) (t : Trim n a)
    (e : AtDomain bottom d a) (l : d+(k+1) ≤ a.rightLen) :
    Deriv n [] (hold d (first k)) a := by
  induction d generalizing a with
  | zero =>
    obtain ⟨r,h,o,g⟩ := Fixed.restore [] t c
    apply Redirect.finish g
    have len := Nat.le_trans l (openedLength o)
    obtain ⟨cr,tr⟩ := o.keep c t
    cases e.afterMany o with
    | all => cases h
    | first =>
      rw [Nat.zero_add] at len
      exact .lam cr.1 (returnLeaf pos cr.2 tr.2 (Nat.le_of_succ_le_succ len) rfl)
  | succ d ih =>
    obtain ⟨r,h,o,g⟩ := Fixed.restore [] t c
    apply Redirect.finish g
    have len := Nat.le_trans l (openedLength o)
    obtain ⟨cr,tr⟩ := o.keep c t
    cases e.afterMany o with
    | all => cases h
    | next z =>
      rw [Nat.succ_add] at len
      exact .lam cr.1 ((ih cr.2 tr.2 z (Nat.le_of_succ_le_succ len)).shift (by simp [Clean]))

theorem blocked (pos : 1 ≤ n) (c : Closed a) (t : Trim n a) (demand :
    Present (witness n a) → Demand n j (witness n a)) (e : AtDomain bottom d a)
    (lt : d < j) (l : d+n ≤ a.rightLen) : False := by
  have h : (witness n a).hit d (n-1) :=
    ⟨by omega,leafMark pos c t e (by omega)⟩
  have u : n ≤ (MixedLock.field d a).rightLen :=
    (demand ⟨_,_,h⟩).2 d _ lt h
  rw [e.short] at u
  omega

end FrontierResearch.JointSupply
