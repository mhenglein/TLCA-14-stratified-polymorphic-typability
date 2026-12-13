import FrontierResearch.ContactCutChain

namespace FrontierResearch.Contact.Local
open Ty Fixed Cut

def ht : Ty → Nat
  | .arr a b => max (ht a) (ht b) + 1
  | .all b => ht b
  | _ => 0

theorem htSub (a : Ty) (h : ∀ i, ht (σ i) = 0) : ht (a.sub σ) = ht a := by
  induction a with
  | atom i => exact h i
  | ref => rfl
  | arr a b ihA ihB => simp only [Ty.sub, ht]; rw [ihA, ihB]
  | all b ih => simp only [Ty.sub, ht]; exact ih

theorem htPrune (a : Ty) : ht (prune n s a) = ht a := by
  induction a generalizing s with
  | atom => rfl
  | ref i =>
    cases h : s i with
    | none => simp [prune, SlotVal, ht, h]
    | some j => simp [prune, SlotVal, ht, h]
  | arr a b ihA ihB => simp only [prune, ht, ihA, ihB]
  | all b ih =>
    rw [prune]
    split
    · simp only [ht, ih]
    · exact ih

theorem htThin (a : Ty) : ht (thin L z a) ≤ rank (mass a) L := by
  induction a with
  | atom | ref => simp [thin, ht]
  | all b ih => exact ih
  | arr a b ihA ihB =>
    rw [thin]
    split
    · rename_i m
      have la := ihA
      have lb := ihB
      have pa := positive a
      have pb := positive b
      have sa : rank (mass a) L < rank (mass (.arr a b)) L :=
        rankStep m (by rw [mass]; omega)
      have sb : rank (mass b) L < rank (mass (.arr a b)) L :=
        rankStep m (by rw [mass]; omega)
      simp only [ht]
      omega
    · simp only [ht]
      exact Nat.zero_le _

theorem htOpenAtom (i d : Nat) (a : Ty) :
    ht (openAt (.atom i) d a) = ht a := by
  induction a generalizing d with
  | atom => rfl
  | ref j => simp only [openAt]; split <;> rfl
  | arr a b ihA ihB => simp only [openAt, ht, ihA, ihB]
  | all b ih => simp only [openAt, ht, ih (d := d+1)]

theorem htLook (i : Nat) (a : Ty) : ht (look i a) = ht a := by
  cases a with
  | all b => rw [look, htOpenAtom, ht]
  | atom | ref | arr => rfl

theorem htView (ks : List Nat) (a : Ty) : ht (view ks a) = ht a := by
  induction ks generalizing a with
  | nil => rfl
  | cons i ks ih => rw [view, ih, htLook]

theorem htClear (n k : Nat) (v : Val) (x : Nat) :
    ht (clear n k v x) = ht (v x) := by
  rw [clear, Function.comp_apply, rise]
  apply htSub
  intro i
  cases i <;> rfl

theorem htPair (e : view ks a = .arr b c) :
    ht a = max (ht b) (ht c) + 1 := by
  rw [← htView ks a, e]
  rfl

theorem htPairStrict (e : view ks a = .arr b c) :
    ht b < ht a ∧ ht c < ht a := by
  rw [htPair e]
  omega

theorem shrinkHt (a : Ty) : ht (shrink n z L a) ≤ L.length := by
  rw [shrink, repair, htSub _ (fun i => by cases i <;> rfl), htPrune]
  exact Nat.le_trans (htThin a) (rankLe _ _)

end FrontierResearch.Contact.Local
