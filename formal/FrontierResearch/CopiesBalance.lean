import FrontierResearch.CopiesChoice

namespace FrontierResearch.Copies
open Ty Term Overlay

/-! If a use of the identity's parameter ends at a free atom,
leading generalization and opening move both terminal leaves together.
The relation remembers only lengths and the references at the ends. -/

def EvenEnds : Ty → Prop
  | .all s => EvenEnds s
  | .arr a b => a.rightLen = b.rightLen ∧ ∀ i, Hit i a ↔ Hit i b
  | _ => False

theorem closeAtEnd (e : ends x a) : Hit d (a.close x d) := by
  induction a generalizing d with
  | atom y => simp [Ty.close,show x = y from e,Hit]
  | ref => contradiction
  | arr _ _ _ ih | all _ ih => exact ih e

theorem hitsClose (a : Ty) : Hit i (a.close x d) ↔ Hit i a ∨ i = d ∧ ends x a := by
  refine ⟨closeRef,?_⟩
  rintro (h | ⟨rfl,h⟩)
  · exact hitClose h
  · exact closeAtEnd h

theorem evenClose (h : EvenEnds t) (e : ∀ z, ends z t.input ↔ ends z t) :
    EvenEnds (t.close x d) := by
  induction t generalizing d with
  | ref | atom => contradiction
  | all _ ih => exact ih h e
  | arr a b =>
    change ∀ z, ends z a ↔ ends z b at e
    refine ⟨by rw [lenClose,lenClose];exact h.1,fun i => ?_⟩
    rw [hitsClose,hitsClose,h.2 i,e x]

theorem preserveEnds (a : Ty) : ends z (a.close x d) ↔ ends z a ∧ z ≠ x := by
  induction a generalizing d with
  | atom y =>
    simp only [Ty.close,ends]
    split <;> simp_all [ends] <;> grind
  | ref => simp [Ty.close,ends]
  | arr _ _ _ ih | all _ ih => exact ih

theorem evenGen (g : Closes n Γ (.arr a b) t j)
    (p : EvenEnds (.arr a b)) (e : ∀ z, ends z a ↔ ends z b) :
    EvenEnds t ∧ (∀ z, ends z t.input ↔ ends z t) := by
  induction g with
  | nil => exact ⟨p,e⟩
  | step _ _ _ ih =>
    refine ⟨evenClose ih.1 ih.2,fun z => ?_⟩
    rw [input,inputClosed,ends,preserveEnds,preserveEnds,ih.2 z]

theorem hitLength (h : Hit d a) :
    (openAt u d a).rightLen = a.rightLen + u.rightLen := by
  induction a generalizing d with
  | atom => contradiction
  | ref j => simp [openAt,show d = j from h,rightLen]
  | all _ ih => exact ih h
  | arr _ _ _ ih =>
    rw [openAt,rightLen,ih h,rightLen]
    omega

theorem notHitAfter (a : Ty) (c : Closed u) : ¬ Hit d (openAt u d a) := by
  induction a generalizing d with
  | atom => exact id
  | ref j =>
    rw [openAt]
    split
    · exact noRef c (Nat.zero_le d)
    · assumption
  | all _ ih | arr _ _ _ ih => exact ih

theorem evenOpen (h : EvenEnds t) (c : Closed u) : EvenEnds (openAt u d t) := by
  induction t generalizing d with
  | atom | ref => contradiction
  | all _ ih => exact ih h
  | arr a b =>
    refine ⟨?_,fun i => ?_⟩
    · by_cases f : Hit d a
      · rw [hitLength f,hitLength ((h.2 d).mp f),h.1]
      · rw [(endOpen a f u).1,(endOpen b (mt (h.2 d).mpr f) u).1,h.1]
    · by_cases eq : i = d
      · subst i
        exact iff_of_false (notHitAfter a c) (notHitAfter b c)
      · rw [openRef a c eq,openRef b c eq,h.2 i]

theorem evenUse (p : EvenEnds t) (g : Opens n t v j) : EvenEnds v := by
  induction g with
  | nil => exact p
  | step _ c _ _ ih => exact ih (evenOpen p c)

end FrontierResearch.Copies
