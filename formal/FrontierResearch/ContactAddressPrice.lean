import FrontierResearch.ContactAddressInit

namespace FrontierResearch.Contact.Local
open Msg Reply Walk Timing

theorem distinctLe (xs : List Nat) : xs.eraseDups.length ≤ xs.length := by
  match xs with
  | [] => exact Nat.le_refl _
  | x::xs =>
    rw [List.eraseDups_cons,List.length_cons,List.length_cons]
    apply Nat.succ_le_succ
    exact Nat.le_trans (distinctLe _) (List.length_filter_le _ _)
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem perMessage (n : Nat) (m : Msg) :
    (refs n m).length * callMarks n ≤ point (callMarks n) (sendMarks n) m := by
  cases m with
  | probe | replay => simp [refs]
  | post _ u => cases u <;> simp [refs,point]
  | transmit =>
    rw [refs]
    split
    · simp
    · have k : 1 ≤ n - 1 := by omega
      have p := Nat.pow_le_pow_right (n := 2) (by decide) k
      change 2 * max 1 (2^(n-1)-1) ≤ 2 * (2^(n-1)-1)
      omega

theorem marksLe (n : Nat) (s : Board) :
    marks n s ≤ points (callMarks n) (sendMarks n) s := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (distinctLe _)) ?_
  induction s with
  | nil => simp [points]
  | cons m s ih =>
    rw [List.flatMap_cons,List.length_append,Nat.add_mul,pointsCons]
    exact Nat.add_le_add (perMessage n m) ih

theorem smaller (a : launch n t = some s) : addressBound n t s ≤ tightBound n t := by
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.le_trans (marksLe n s) (Nat.le_of_eq ((prices a).2 _ _))

end FrontierResearch.Contact.Local
