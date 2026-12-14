import FrontierResearch.MixedPairExact

namespace FrontierResearch.MixedLock
open Term Ty Span Shell

/-- Domain d on the right path, retaining the intervening binders.
Past the last arrow return the terminal atom with its binders. -/
def field (d : Nat) : Ty → Ty
  | .all b => .all (field d b)
  | .arr a b => match d with
      | 0 => a
      | j+1 => field j b
  | t => t

theorem well (g : a.ok r) (d : Nat) : (field d a).ok r := by
  induction a generalizing d r with
  | all _ ih => exact ih (r := r.down) g d
  | arr _ _ _ ih =>
    cases d with
    | zero => exact g.1
    | succ j => exact ih g.2 _
  | atom | ref => exact g

theorem closes (a : Ty) (d : Nat) : field d (a.close x i) = (field d a).close x i := by
  induction a generalizing d i with
  | atom => simp only [field,Ty.close]; split <;> rfl
  | ref => rfl
  | all _ ih => exact congrArg Ty.all (ih _)
  | arr _ _ _ ih =>
    cases d with
    | zero => rfl
    | succ j => exact ih j

theorem opens (a : Ty) (l : d < a.rightLen) :
    field d (openAt u i a) = openAt u i (field d a) := by
  induction a generalizing d i with
  | atom | ref => exact (Nat.not_lt_zero d l).elim
  | all _ ih => exact congrArg Ty.all (ih (i := i+1) l)
  | arr _ _ _ ih =>
    cases d with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ l)

end FrontierResearch.MixedLock
