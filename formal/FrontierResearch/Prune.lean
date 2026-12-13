import FrontierResearch.Return

namespace FrontierResearch.Ty

/-- Every binder actually binds at least one occurrence and can be opened. -/
def Trim (n : Nat) : Ty → Prop
  | .arr a b => Trim n a ∧ Trim n b
  | .all a => (0 < a.level 0 ∧ a.level 0 ≤ n) ∧ Trim n a
  | _ => True

def live (n : Nat) (a : Ty) := decide (0 < a.level 0 ∧ a.level 0 ≤ n)

/-- When a binder is removed, its occurrences become one spare atom.
An index that survives is renumbered according to the enclosing binders. -/
abbrev Slots := Nat → Option Nat
def liftSlots (s : Slots) : Slots
  | 0 => some 0
  | i+1 => (s i).map Nat.succ

def dropSlot (s : Slots) : Slots
  | 0 => none
  | i+1 => s i

def SlotVal : Option Nat → Ty
  | none => .atom 0
  | some i => .ref i

def prune (n : Nat) (s : Slots) : Ty → Ty
  | .atom x => .atom (x+1)
  | .ref i => SlotVal (s i)
  | .arr a b => .arr (prune n s a) (prune n s b)
  | .all b =>
    if live n b then .all (prune n (liftSlots s) b)
    else prune n (dropSlot s) b

def Links (s : Slots) (i j : Nat) := ∀ k, s k = some j ↔ i = k

theorem Links.lift (h : Links s i j) : Links (liftSlots s) (i+1) (j+1) := by
  rintro (_|k)
  · simp [liftSlots]
  · cases e : s k <;> have t := h k <;> rw [e] at t <;> simp [liftSlots, e, ← t]

theorem Links.drop (h : Links s i j) : Links (dropSlot s) (i+1) j := by
  rintro (_|k)
  · simp [dropSlot]
  · simp [dropSlot, h k]

theorem Links.here (s : Slots) : Links (liftSlots s) 0 0 := by
  rintro (_|k)
  · simp [liftSlots]
  · cases e : s k <;> simp [liftSlots, e]

theorem Links.self (i : Nat) : Links some i i := fun k => by simp [eq_comm]

theorem pruneLevel (a : Ty) (h : Links s i j) :
    (prune n s a).level j = a.level i := by
  induction a generalizing s i j with
  | atom => rfl
  | ref k =>
    have t := h k
    cases e : s k <;> rw [e] at t <;> simp [prune,e,SlotVal,level,← t,eq_comm]
  | arr _ _ l r => rw [prune, level, level, l h, r h]
  | all b p =>
    rw [prune]
    split
    · exact p h.lift
    · exact p h.drop

theorem pruned (a : Ty) : Trim n (prune n s a) := by
  induction a generalizing s with
  | atom => exact True.intro
  | ref k => cases e : s k <;> simp [prune,e,SlotVal,Trim]
  | arr _ _ l r => exact ⟨l,r⟩
  | all b p =>
    rw [prune]
    split
    · rename_i h
      refine ⟨?_,p⟩
      rw [pruneLevel b (Links.here _)]
      exact of_decide_eq_true h
    · exact p

def SafeSlots (s : Slots) (d e : Nat) := ∀ i, i < d → ∀ j, s i = some j → j < e

theorem pruneScope (h : a.ok (.scope d)) (f : SafeSlots s d e) :
    (prune n s a).ok (.scope e) := by
  induction a generalizing d e s with
  | atom => trivial
  | ref k =>
    rw [prune]
    cases eq : s k with
    | none => trivial
    | some j => exact f k h j eq
  | arr _ _ l r => exact ⟨l h.1 f,r h.2 f⟩
  | all b p =>
    rw [prune]
    split
    · apply p (d := d+1) (e := e+1) h
      rintro (_|i) lt j eq
      · simp [liftSlots] at eq; omega
      · cases z : s i with
        | none => simp [liftSlots,z] at eq
        | some k =>
          have := f i (by omega) k z
          simp [liftSlots,z] at eq
          omega
    · apply p (d := d+1) h
      rintro (_|i) lt j eq
      · contradiction
      · exact f i (by omega) j eq

theorem pruneClosed (c : Closed a) : Closed (prune n s a) :=
  pruneScope c (by intro i h; omega)

theorem pruneCongr (c : a.ok (.scope d)) (h : ∀ i, i < d → s i = r i) :
    prune n s a = prune n r a := by
  induction a generalizing s r d with
  | atom => rfl
  | ref i => simp [prune, h i c]
  | arr _ _ l p => rw [prune, prune, l c.1 h, p c.2 h]
  | all a p =>
    simp only [prune]
    split
    · congr 1
      apply p (d := d+1) c
      rintro (_|i) lt
      · rfl
      · simp [liftSlots,h i (by omega)]
    · apply p (d := d+1) c
      rintro (_|i) lt
      · rfl
      · exact h i (by omega)

theorem pruneFresh (h : a.ok (.fresh x)) : (prune n s a).ok (.fresh (x+1)) := by
  induction a generalizing s with
  | atom i => exact Nat.succ_ne_succ_iff.mpr (show x ≠ i from h)
  | ref i => cases e : s i <;> simp [prune,e,SlotVal,ok,Guard.refOK,Guard.atomOK]
  | arr _ _ l r => exact ⟨l h.1,r h.2⟩
  | all _ p => rw [prune]; split <;> exact p h

theorem pruneOpen (a : Ty) (h : Links s i j) (c : Closed u) :
    prune n s (openAt u i a) = openAt (prune n some u) j (prune n s a) := by
  induction a generalizing s i j with
  | atom => rfl
  | ref k =>
    by_cases e : i = k
    · simp only [openAt, if_pos e, prune, (h k).mpr e, SlotVal, if_true]
      exact pruneCongr c (by intro v lt; omega)
    · have v := mt (h k).mp e
      cases z : s k with
      | none => simp [openAt,e,prune,z,SlotVal]
      | some l =>
        have ne : j ≠ l := fun r => v (r.symm ▸ z)
        simp [openAt,e,prune,z,SlotVal,ne]
  | arr _ _ l r => rw [openAt, prune, prune, openAt, l h, r h]
  | all b p =>
    have e : live n (openAt u (i+1) b) = live n b := by
      simp only [live, innerOpen b (Nat.zero_lt_succ _) c]
    rw [openAt, prune, prune, e]
    split
    · exact congrArg Ty.all (p h.lift)
    · exact p h.drop

end FrontierResearch.Ty
