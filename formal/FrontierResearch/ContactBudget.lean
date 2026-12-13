import FrontierResearch.ContactFront
import FrontierResearch.ContactTight

namespace FrontierResearch.Contact.Trial
open Walk

/-- Store the factors, leaving the large power unevaluated. -/
structure Budget where
  jobs : Nat
  mass : Nat
  exponent : Nat
  deriving Repr

def Budget.value (b : Budget) := b.jobs + b.mass * 48 ^ b.exponent + 1

def Budget.more (b : Budget) (spent : Nat) : Bool :=
  if b.mass = 0 then decide (spent ≤ b.jobs)
  else if spent ≤ b.exponent then true
  else decide (spent < b.value)

theorem Budget.more_iff (b : Budget) (spent : Nat) :
    b.more spent = true ↔ spent < b.value := by
  unfold more
  split
  · rename_i e; simp [value,e,Nat.lt_succ_iff]
  split
  · have p : b.exponent < 48^b.exponent :=
      Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_left (by decide : 2 ≤ 48) _)
    have q := Nat.mul_le_mul_right (48^b.exponent) (show 1 ≤ b.mass by omega)
    rw [Nat.one_mul] at q
    unfold value
    exact iff_of_true rfl (by omega)
  · exact decide_eq_true_iff

def syntaxBudget (n : Nat) (t : Term) : Budget :=
  ⟨nodes t,bill 1 8 t,bill (callMarks n) (sendMarks n) t⟩

theorem syntaxBudget_value (n : Nat) (t : Term) :
    (syntaxBudget n t).value = tightCutoff n t := rfl

/-- Unknown means that the deadline, rather than local failure, stopped
the run. Only a separate bound theorem licenses treating it as a no. -/
def drive (next : α → Option (List α)) (b : Budget) (spent : Nat) (xs : List α) : Result :=
  if xs.isEmpty then .no
  else if _h : b.more spent then
    match advance next xs with
    | none => .yes
    | some ys => drive next b (spent+1) ys
  else .unknown
termination_by b.value - spent
decreasing_by have := (b.more_iff _).mp _h; omega

theorem drive_eq (next : α → Option (List α)) (b : Budget) (spent : Nat) (xs : List α) :
    drive next b spent xs = explore next (b.value-spent) xs := by
  rw [drive]
  cases xs with
  | nil => simp [explore_nil]
  | cons x xs =>
    simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte]
    split
    · rename_i h
      have := (b.more_iff _).mp h
      rw [show b.value-spent = b.value-(spent+1)+1 by omega,explore]
      cases e : advance next (x::xs) with
      | none => rfl
      | some ys => exact drive_eq next b _ ys
    · rename_i h
      rw [b.more_iff] at h
      rw [show b.value-spent = 0 by omega]
      rfl
termination_by b.value - spent
decreasing_by omega

def runFront (n : Nat) (b : Budget) (t : Term) := drive (expand n) b 0 [start t]

theorem runYes : runFront n b t = .yes ↔ Hit (expand n) b.value (start t) := by
  simp [runFront,drive_eq,exploreYes]

theorem runNo : runFront n b t = .no ↔ rejects n b.value t = true := by
  simp [runFront,drive_eq,exploreNo,rejects]

end FrontierResearch.Contact.Trial
