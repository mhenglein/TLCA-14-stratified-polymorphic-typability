import FrontierResearch.ContactCutRepair

/-! The interior of a chain is private. Keep its first k layers
unconditionally. Use the common weight cut below them. -/
namespace FrontierResearch.Contact.Cut
open Ty Fixed

def inside (k : Nat) (L : List Nat) (z : Nat) : Ty → Ty
  | .arr a b => match k with
    | 0 => thin L z (.arr a b)
    | j+1 => .arr (inside j L z a) (inside j L z b)
  | .all a => .all (inside k L z a)
  | a => a

theorem boundary (h : layers k a ⊆ L) : inside k L z a = thin L z a := by
  induction a generalizing k with
  | atom | ref => rfl
  | all _ ih => exact congrArg Ty.all (ih h)
  | arr a b l r =>
    cases k with
    | zero => rfl
    | succ j =>
      obtain ⟨m,p,q⟩ := coveredPair h
      rw [inside,thin,if_pos m]
      simp only [l p,r q]

/-- The next j leading binders will be removed. Below that prefix,
a closed subtree is untouched by all remaining openings. -/
def Saved (j k : Nat) (L : List Nat) : Ty → Prop
  | .arr a b => (Closed (.arr a b) → layers k (.arr a b) ⊆ L) ∧
    match k with
    | 0 => True
    | i+1 => Saved 0 i L a ∧ Saved 0 i L b
  | .all a => (j = 0 → Closed (.all a) → layers k (.all a) ⊆ L) ∧ Saved (j-1) k L a
  | _ => True

theorem savedEnd (h : layers k a ⊆ L) : Saved 0 k L a := by
  induction a generalizing k with
  | atom | ref => trivial
  | all _ ih => exact ⟨fun _ _ => h,ih h⟩
  | arr a b l r =>
    refine ⟨fun _ => h,?_⟩
    cases k with
    | zero => trivial
    | succ j => exact ⟨l (coveredPair h).2.1,r (coveredPair h).2.2⟩

theorem savedClosed (s : Saved 0 k L a) (c : Closed a) : layers k a ⊆ L := by
  cases a with
  | atom | ref => exact List.nil_subset _
  | all => exact s.1 rfl c
  | arr => exact s.1 c

theorem savedRoot (s : Saved 0 k L (openAt u d a)) (c : Closed a) : layers k a ⊆ L := by
  rw [(unchanged (weaken c (Nat.zero_le d))).1] at s
  exact savedClosed s c

theorem savedBack (s : Saved j k L (openAt u d a)) (le : j ≤ a.leading) : Saved j k L a := by
  induction a generalizing d j k with
  | atom | ref => trivial
  | all a ih =>
    refine ⟨fun e => savedRoot (e ▸ s),ih (d := d+1) s.2 ?_⟩
    rw [leading] at le
    omega
  | arr a b l r =>
    have e := Nat.eq_zero_of_le_zero le
    subst j
    refine ⟨savedRoot s,?_⟩
    cases k with
    | zero => trivial
    | succ j => exact ⟨l (d := d) s.2.1 (Nat.zero_le _),r (d := d) s.2.2 (Nat.zero_le _)⟩

theorem insideLevel (e : a.level d ≤ k+1) :
    (inside k L z a).level d = a.level d := by
  induction a generalizing k d with
  | atom | ref => rfl
  | all _ ih => exact ih (d := d+1) e
  | arr a b l r =>
    cases k with
    | zero => exact Nat.le_antisymm (thinLevelLe _) (by rw [absent e]; exact Nat.zero_le _)
    | succ j =>
      obtain ⟨u,v⟩ := Batch.costLe.mp e
      simp only [inside,level,l u,r v]

theorem insideOpen (c : Closed u) (s : Saved j k L (openAt u d a))
    (le : j ≤ a.leading) (e : a.level d ≤ k+1) :
    inside k L z (openAt u d a) = openAt (thin L z u) d (inside k L z a) := by
  induction a generalizing k d j with
  | atom => rfl
  | ref i =>
    have eq := Nat.eq_zero_of_le_zero le
    subst j
    simp only [openAt,inside] at *
    split at s <;> rename_i h
    · simp only [if_pos h]
      exact boundary (savedClosed s c)
    · simp only [if_neg h]
      rfl
  | all _ ih =>
    rw [leading] at le
    exact congrArg Ty.all (ih (d := d+1) s.2 (by omega) e)
  | arr a b l r =>
    cases k with
    | zero =>
      have t := absent e
      rw [noHit _ _ t,noHit _ _ ((insideLevel (L := L) (z := z) e).trans t)]
    | succ j =>
      obtain ⟨p,q⟩ := Batch.costLe.mp e
      simp only [openAt,inside,l s.2.1 (Nat.zero_le _) p,r s.2.2 (Nat.zero_le _) q]

def interim (n z : Nat) (L : List Nat) (a : Ty) := repair n z (inside (n-1) L z a)

theorem interimAll (m : Trim n (.all b)) :
    interim n z L (.all b) = .all (interim n z L b) := by
  have e : live n (inside (n-1) L z b) := by
    rw [live,insideLevel (Nat.le_trans m.1.2 (by omega))]
    exact decide_eq_true m.1
  rw [interim,inside,repair,prune,if_pos e,liftSome]
  rfl

theorem interimLevel (e : a.level d ≤ n) : (interim n z L a).level d = a.level d := by
  rw [interim,repair,subLevel _ (properRestore n _),pruneLevel _ (Links.self _),
    insideLevel (Nat.le_trans e (by omega))]

theorem interimOpen (c : Closed u) (s : Saved j (n-1) L (openAt u 0 a))
    (le : j ≤ a.leading) (e : a.level 0 ≤ n) :
    interim n z L (openAt u 0 a) = openAt (shrink n z L u) 0 (interim n z L a) := by
  rw [interim,insideOpen c s le (Nat.le_trans e (by omega)),repair,
    pruneOpen _ (Links.self _) (thinScope c),subOpen _ (properRestore n _)]
  rfl

theorem leadingLe (a : Ty) : a.leading ≤ (openAt u d a).leading := by
  induction a generalizing d with
  | atom | ref | arr => exact Nat.zero_le _
  | all _ ih => exact Nat.succ_le_succ (ih (d := d+1))

theorem interior (p : Opens n a b j) (c : Closed a) (m : Trim n a)
    (g : Saved 0 (n-1) L b) (le : j ≤ a.leading) :
    Saved j (n-1) L a ∧ Opens n (interim n z L a) (interim n z L b) j := by
  induction p with
  | nil => exact ⟨g,.nil⟩
  | @step u t b j e cu mu _ ih =>
    have l : j ≤ t.leading := Nat.le_of_succ_le_succ le
    obtain ⟨s,w⟩ := ih (scopeOpen c cu) (m.2.openAt cu mu) g (Nat.le_trans l (leadingLe _))
    -- A later opening cannot touch a closed subtree inside t.
    have f := savedBack s l
    have ps : Proper n (shrink n z L ∘ (fun _ => u)) := shrinkProper (fun _ => ⟨cu,mu⟩)
    refine ⟨⟨?_,f⟩,?_⟩
    · intro h; contradiction
    rw [interimAll m]
    apply Opens.step (u := shrink n z L u) _ (ps 0).1 (ps 0).2
    · rw [← interimOpen cu s l e]
      exact w
    · rw [interimLevel e]
      exact e

end FrontierResearch.Contact.Cut
