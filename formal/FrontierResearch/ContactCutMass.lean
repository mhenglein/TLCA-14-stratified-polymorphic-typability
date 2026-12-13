import FrontierResearch.ContactLift

/-! Bound a simultaneous cut by the number of distinct weights it can
encounter. Repetitions in the list only weaken the estimate. -/
namespace FrontierResearch.Contact.Cut
open Ty

/-- Use the same decision at every copy, even underneath a universal. -/
def thin (L : List Nat) (z : Nat) : Ty → Ty
  | .atom i => .atom i
  | .ref i => .ref i
  | .arr a b =>
    if mass (.arr a b) ∈ L then .arr (thin L z a) (thin L z b) else .atom z
  | .all b => .all (thin L z b)

def rank (w : Nat) : List Nat → Nat
  | [] => 0
  | i :: L => if i ≤ w then rank w L + 1 else rank w L

theorem rankLe (w : Nat) (L : List Nat) : rank w L ≤ L.length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i L ih => rw [rank,List.length_cons]; split <;> omega

theorem rankMono (L : List Nat) (h : u ≤ w) : rank u L ≤ rank w L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i L ih => rw [rank,rank]; split <;> split <;> omega

theorem rankStep (m : w ∈ L) (h : u < w) : rank u L < rank w L := by
  induction L with
  | nil => contradiction
  | cons i L ih =>
    rw [rank,rank]
    rcases List.mem_cons.mp m with rfl | t
    · have := rankMono L (Nat.le_of_lt h)
      split <;> split <;> omega
    · have := ih t
      split <;> split <;> omega

theorem powLe (h : i ≤ j) : 48^i ≤ (48:Nat)^j :=
  Nat.pow_le_pow_right (by decide) h

theorem thinRank (a : Ty) : mass (thin L z a) ≤ 48 ^ rank (mass a) L := by
  have one (b : Ty) : 1 ≤ 48 ^ rank (mass b) L := Nat.one_le_pow _ _ (by decide)
  induction a with
  | atom | ref => exact one _
  | all _ ih => exact ih
  | arr a b l r =>
    rw [thin]
    split
    · rename_i m
      have ma := positive a
      have mb := positive b
      have sa := rankStep (u := mass a) m (by rw [mass]; omega)
      have sb := rankStep (u := mass b) m (by rw [mass]; omega)
      have pa := Nat.le_trans l (powLe (show rank (mass a) L ≤
        rank (mass (.arr a b)) L - 1 by omega))
      have pb := Nat.le_trans r (powLe (show rank (mass b) L ≤
        rank (mass (.arr a b)) L - 1 by omega))
      have eq := Nat.pow_succ 48 (rank (mass (.arr a b)) L - 1)
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)] at eq
      rw [eq,mass]
      omega
    · exact one _

theorem thinBound (a : Ty) (h : L.length ≤ k) : mass (thin L z a) ≤ 48 ^ k :=
  Nat.le_trans (thinRank a) (powLe (Nat.le_trans (rankLe _ _) h))

end FrontierResearch.Contact.Cut
