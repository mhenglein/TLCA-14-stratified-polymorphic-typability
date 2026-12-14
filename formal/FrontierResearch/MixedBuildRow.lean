import FrontierResearch.MixedLowerRead

namespace FrontierResearch.MixedBuild
open Ty SpineBound MixedLower

abbrev Cell := {b : Ty // Closed b}

structure Row where
  height : Nat
  slot : Nat → Option Cell

def Row.drop (a : Row) (j : Nat) : Row := ⟨a.height-j,fun i => a.slot (j+i)⟩

theorem Row.eqOf {a b : Row} (e : a.height = b.height) (s : ∀ i, a.slot i = b.slot i) :
    a = b := by
  cases a
  cases b
  exact congr (congrArg Row.mk e) (funext s)

theorem Row.twice (a : Row) (j l) : (a.drop j).drop l = a.drop (j+l) := by
  simp [Row.drop,Nat.add_assoc,Nat.sub_sub]

theorem Row.zero (a : Row) : a.drop 0 = a := by simp [Row.drop]

def Row.set (a : Row) (i : Nat) (x : Cell) : Row :=
  ⟨a.height,fun j => if i=j then some x else a.slot j⟩

theorem Row.past (a : Row) (x : Cell) (l : i < j) : (a.set i x).drop j = a.drop j := by
  refine Row.eqOf rfl ?_
  intro r
  exact if_neg (by omega : i ≠ j+r)

theorem Row.advance (a : Row) (x : Cell) (i) :
    (a.set (i+1) x).drop 1 = (a.drop 1).set i x := by
  refine Row.eqOf rfl ?_
  intro r
  simp [Row.drop,Row.set,Nat.add_comm 1]

def pick (s : Option Cell) (x : Ty) : Ty := match s with
  | none => x
  | some v => v.val

theorem pickClosed (s : Option Cell) (c : Closed x) : Closed (pick s x) := by
  cases s with
  | none => exact c
  | some v => exact v.property

def raw (p : Nat) (a : Row) : Ty :=
  if a.height = 0 then .atom 0 else
    .arr (pick (a.slot 0) (.ref p)) (.all (raw p (a.drop 1)))
termination_by a.height
decreasing_by simp only [Row.drop]; omega

def form (p : Nat) (a : Row) := bindAll (p+1) (raw p a)

theorem scope (p) (a : Row) : (raw p a).ok (.scope (p+1)) := by
  induction j : a.height using Nat.strongRecOn generalizing a with
  | ind j ih =>
    rw [raw]
    split
    · trivial
    · refine ⟨?_,Ty.weaken (ih _ (by simp [Row.drop]; omega) (a.drop 1) rfl)
        (Nat.le_succ _)⟩
      cases a.slot 0 with
      | none => exact Nat.lt_succ_self _
      | some v => exact Ty.weaken v.property (Nat.zero_le _)

theorem valid (p) (a : Row) : Closed (form p a) :=
  TailDemand.bindScope _ (by rw [Nat.zero_add]; exact scope p a)

end FrontierResearch.MixedBuild
