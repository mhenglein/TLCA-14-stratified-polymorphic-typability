import FrontierResearch.ContactTight

namespace FrontierResearch.Contact.Walk

/-- Each node can contribute at most two prices, and a leaf contributes one. -/
theorem billLe (hc : c ≤ H) (hd : d ≤ H) (t : Term) :
    bill c d t + H ≤ 2 * nodes t * H := by
  induction t with
  | var => simp only [bill,nodes,Nat.mul_one]; omega
  | lam => simp only [bill,nodes,Nat.mul_add,Nat.add_mul,Nat.mul_one]; omega
  | app f u l r =>
    cases f <;> simp only [bill,nodes,Nat.mul_add,Nat.add_mul,Nat.mul_one] at * <;> omega

theorem marksLe (pos : 1 ≤ n) :
    callMarks n ≤ allowance n ∧ sendMarks n ≤ allowance n := by
  have l := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le n 1)
  have m := Nat.pow_le_pow_right (n := 2) (by decide) pos
  have d : 2^(n-1) - 1 ≤ 2^n - 1 := by omega
  constructor
  · unfold callMarks allowance
    rw [Nat.add_mul,Nat.one_mul]
    omega
  · unfold sendMarks allowance
    rcases n with _ | n
    · contradiction
    exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.two_pow_pos _)) d

theorem strictlySmaller (pos : 1 ≤ n) (t : Term) : tightCutoff n t < cutoff n t := by
  have h : bill 1 8 t < 8 * (2 * nodes t) := by
    rw [Nat.mul_comm 8]
    have := billLe (c := 1) (by decide : 1 ≤ 8) (Nat.le_refl 8) t
    omega
  obtain ⟨l,r⟩ := marksLe pos
  have e := Nat.le_trans (Nat.le_add_right _ _) (billLe l r t)
  have f := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide : 0 < 48)
    (n := bill (callMarks n) (sendMarks n) t))
  have g := Nat.mul_le_mul_left (8 * (2 * nodes t)) (Nat.pow_le_pow_right (by decide : 0 < 48) e)
  unfold tightCutoff cutoff tightBound contactBound
  omega

end FrontierResearch.Contact.Walk
