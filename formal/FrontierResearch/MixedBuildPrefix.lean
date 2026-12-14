import FrontierResearch.MixedBuildRow

namespace FrontierResearch.MixedBuild
open Ty SpineBound MixedLower

theorem cost (p) (a : Row) (i) : (raw p a).level i ≤ p+2-i := by
  induction j : a.height using Nat.strongRecOn generalizing a i with
  | ind j ih =>
    by_cases l : p < i
    · rw [(Ty.unchanged (u := .atom 0) (Ty.weaken (scope p a) l)).2]
      omega
    rw [raw]
    split
    · simp [level]
    · have z := ih (a.drop 1).height (by simp [Row.drop]; omega) (a.drop 1) (i+1) rfl
      rw [level,level]
      cases a.slot 0 with
      | some v =>
        rw [pick,(Ty.unchanged (u := .atom 0) (Ty.weaken v.property (Nat.zero_le i))).2]
        unfold forkCost
        split <;> omega
      | none =>
        rw [pick,level]
        unfold forkCost
        split <;> split <;> omega

theorem flexible (p) (a : Row) : TailDemand.Budget (p+2) (p+1) (raw p a) :=
  fun i _ => Nat.le_trans (cost p a i) (Nat.sub_le _ _)

theorem expose (p) {a : Row} (m : 0 < a.height) (x : Ty) :
    openAt x p (raw p a) = .arr (pick (a.slot 0) x) (.all (raw p (a.drop 1))) := by
  rw [raw,if_neg (by omega),openAt,openAt,(Ty.unchanged (scope p _)).1]
  cases a.slot 0 with
  | some v => rw [pick,(Ty.unchanged (Ty.weaken v.property (Nat.zero_le p))).1]; rfl
  | none => simp [pick,openAt]

theorem setRaw (a : Row) (v : Cell) (h : a.slot i = none) (g : i ≤ p) :
    raw p (a.set i v) = openAt v.val (p-i) (raw p a) := by
  induction i generalizing a with
  | zero =>
    rw [raw,raw.eq_def p a,show (a.set 0 v).height = a.height from rfl]
    split
    · rfl
    rw [a.past v (by decide : 0 < 1), Nat.sub_zero,openAt,openAt,
      (Ty.unchanged (scope p _)).1,h]
    simp [Row.set,pick,openAt]
  | succ i ih =>
    rw [raw,raw.eq_def p a,show (a.set (i+1) v).height = a.height from rfl]
    split
    · rfl
    have f : (a.drop 1).slot i = none := by simp [Row.drop,Nat.add_comm 1,h]
    rw [a.advance,openAt,openAt,ih _ f (by omega),show p-i=p-(i+1)+1 by omega,
      show (a.set (i+1) v).slot 0 = a.slot 0 by simp [Row.set]]
    cases a.slot 0 with
    | some w => rw [pick,(Ty.unchanged (Ty.weaken w.property (Nat.zero_le _))).1]
    | none => rw [pick,openAt,if_neg (by omega : p-(i+1) ≠ p)]

end FrontierResearch.MixedBuild
