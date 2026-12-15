import FrontierResearch.CopiesMasks
import FrontierResearch.CopiesChainSize
import FrontierResearch.CopiesChainClosed

namespace FrontierResearch.Copies
open Ty Term Overlay

open Binding

theorem pairLength (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  unfold pairs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega

theorem conflictBound (mask : Pair s m → Bool) :
    (conflicts mask).length ≤ (s*m)*(s*m) := by
  unfold conflicts
  rw [List.length_map]
  apply Nat.le_trans (List.length_filter_le _ _)
  simp [pairLength,cells]

theorem groupsCost (k m : Nat) (is : List (Fin s)) :
    weight ((is.map (fun i => (List.finRange m).map (cell i))).map (groupTest k)) =
      ((17+5*k)*(m+1)+1)*is.length := by
  induction is with
  | nil => simp [weight]
  | cons i is ih =>
    rw [List.map_cons,List.map_cons,List.length_cons,Nat.mul_succ]
    simp only [weight,List.map_cons,List.sum_cons,groupSize,List.length_map,
      List.length_finRange] at *
    omega

/-- The full template, before deleting any of the optional conflicts. -/
def capacity (n s m : Nat) :=
  3 + 4*(s*m) + ((17+5*(n-1))*(m+1)+1)*s + 6*((s*m)*(s*m))

theorem maskBound (n : Nat) (mask : Pair s m → Bool) :
    Scoped 0 (maskedTerm n mask) ∧ size (maskedTerm n mask) ≤ capacity n s m := by
  refine ⟨hitClosed _ _ _,?_⟩
  rw [maskedTerm,hitSize,groups,groupsCost,List.length_finRange,capacity]
  have := conflictBound mask
  omega

theorem maskOrder (n : Nat) (pos : 2 ≤ n) {a b : Pair s m → Bool}
    (inc : ∀ e, a e = true → b e = true) (h : Typable n (maskedTerm n b)) :
    Typable n (maskedTerm n a) := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨S,p,q⟩ := readHit (k := k) (cs := groups s m) (es := conflicts b) h
    exact buildHit (k := k) pos ⟨S,p,(avoidMask S a).mpr
      fun i v j w e => (avoidMask S b).mp q i v j w (inc _ e)⟩

end FrontierResearch.Copies
