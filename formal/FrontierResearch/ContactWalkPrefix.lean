import FrontierResearch.ContactTrace
import FrontierResearch.ContactStrong

namespace FrontierResearch.Contact.Walk
open Ty Fixed Msg Reply

theorem massClose (a : Ty) (i d : Nat) : mass (a.close i d) = mass a := by
  induction a generalizing d with
  | atom => rw [close]; split <;> rfl
  | _ => simp_all [close,mass]

theorem massPack (js : List Nat) (a : Ty) : mass (pack js a) = mass a := by
  induction js with
  | nil => rfl
  | cons i t ih =>
    rw [pack,bindKey]
    split
    · exact ih
    · rw [mass,massClose,ih]

theorem smallChild (h : Valid n v s) (m : Next s y x) : mass (v y) < mass (v x) := by
  cases m with
  | left p | right p =>
    have a := h _ p
    simp only [Holds,read] at a
    rw [a,massPack,mass]
    have := positive (v y)
    omega

theorem tooDeep (h : Valid n v s) (l : Leak s i d x) : d < depth i (v x) := by
  induction l with
  | hit p =>
    have a := h _ p
    simp only [Holds,read] at a
    simp [a,depth]
  | left p e _ ih | right p e _ ih =>
    have a := h _ p
    simp only [Holds,read] at a
    rw [a,depthPack _ e,depth]
    exact Nat.lt_of_not_ge fun g => (Nat.not_le.mpr ih) (by
      have := Batch.costLe.mp g; omega)

/-- Every suffix of a successful loose run starts on a safe board.
This uses readback. It need not track a bad path across rewrites. -/
theorem everyPrefix (pos : 1 ≤ n) (h : Finishes n q s) : Safe s := by
  obtain ⟨v,_,_,p⟩ := h.sound pos
  constructor
  · intro x
    suffices ∀ d, ∀ y, mass (v y) = d → Acc (Next s) y from this _ x rfl
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      rintro y rfl
      exact .intro _ (fun z e => ih _ (smallChild p e) z rfl)
  · exact fun {i d x} m l =>
      Nat.not_lt.mpr (show depth i (v x) ≤ d from p _ m) (tooDeep p l)

end FrontierResearch.Contact.Walk
