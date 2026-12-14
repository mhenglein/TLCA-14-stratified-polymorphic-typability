import FrontierResearch.TailDemandSeries

namespace FrontierResearch.TailDemand
open Ty SpineBound

theorem Series.eqOf {a b : Series} (h : a.height = b.height) (e : ∀ i, a.hit i ↔ b.hit i) :
    (a : Series) = b := by
  cases a
  cases b
  exact congr (congrArg Series.mk h) (funext fun i => propext (e i))

theorem Series.twice (a : Series) (j l) : (a.drop j).drop l = a.drop (j+l) := by
  apply Series.eqOf (Nat.sub_sub ..)
  simp [Series.drop,Nat.add_assoc]

theorem bindScope {b : Ty} (p) (c : b.ok (.scope (i+p))) : (bindAll p b).ok (.scope i) := by
  induction p generalizing i with
  | zero => exact c
  | succ p ih =>
    exact ih (i := i+1) (by rw [show i+1+p=i+(p+1) by omega]; exact c)

theorem bindNext (p) (b : Ty) : bindAll p (.all b) = bindAll (p+1) b := by
  induction p with
  | zero => rfl
  | succ p ih => exact congrArg Ty.all ih

open scoped Classical in
/-- The outer p+1 quantifiers cover the first p+1 positions.
Each new arrow introduces the next quantifier in its codomain.
An adjustable input therefore always refers to index p. -/
noncomputable def raw (k p : Nat) (a : Series) : Ty :=
  if a.height = 0 then .atom 0 else
    .arr (if a.hit 0 then bindAll (p+1) (raw k p (a.drop (k+1))) else .ref p)
      (.all (raw k p (a.drop 1)))
termination_by a.height
decreasing_by all_goals simp only [Series.drop]; omega

noncomputable def form (k p : Nat) (a : Series) := bindAll (p+1) (raw k p a)

theorem scope (k p : Nat) (a : Series) : (raw k p a).ok (.scope (p+1)) := by
  induction j : a.height using Nat.strongRecOn generalizing a with
  | ind j ih =>
    rw [raw]
    split
    · trivial
    · refine ⟨?_,Ty.weaken (ih (a.drop 1).height (by simp [Series.drop]; omega) _ rfl)
        (Nat.le_succ _)⟩
      split
      · apply Ty.weaken (d := 0) _ (Nat.zero_le _)
        apply bindScope
        rw [Nat.zero_add]
        exact ih _ (by simp [Series.drop]; omega) _ rfl
      · exact Nat.lt_succ_self _

theorem valid (k p : Nat) (a : Series) : Closed (form k p a) :=
  bindScope _ (by rw [Nat.zero_add]; exact scope k p a)

end FrontierResearch.TailDemand
