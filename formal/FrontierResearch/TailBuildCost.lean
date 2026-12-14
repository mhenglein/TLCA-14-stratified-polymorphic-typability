import FrontierResearch.TailBuildForm

namespace FrontierResearch.TailDemand
open Ty SpineBound

theorem cost (k p) (a : Series) (i) : (raw k p a).level i ≤ p+2-i := by
  induction j : a.height using Nat.strongRecOn generalizing a i with
  | ind j ih =>
    by_cases l : p < i
    · rw [(Ty.unchanged (u := .atom 0) (Ty.weaken (scope k p a) l)).2]
      omega
    rw [raw]
    split
    · simp [level]
    · have z := ih (a.drop 1).height (by simp [Series.drop]; omega) (a.drop 1) (i+1) rfl
      rw [level,level]
      split
      · change forkCost ((form k p (a.drop (k+1))).level i) _ ≤ _
        rw [(Ty.unchanged (u := .atom 0) (Ty.weaken (valid k p _) (Nat.zero_le i))).2]
        unfold forkCost
        split <;> omega
      · rw [level]
        unfold forkCost
        split <;> split <;> omega

theorem accessAt (b : Ty) (p i) :
    openAt u i (bindAll p b) = bindAll p (openAt u (i+p) b) ∧
    (bindAll p b).level i = b.level (i+p) := by
  induction p generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ p ih =>
    obtain ⟨e,z⟩ := ih (i+1)
    rw [show i+1+p=i+(p+1) by omega] at e z
    exact ⟨congrArg Ty.all e,z⟩

/-- Opening one binder leaves all lower levels unchanged. Distinct
openings commute when both replacements have no free references. -/
theorem cross (a : Ty) (e : i ≠ j) (c : Closed u) (g : Closed v) :
    openAt u i (openAt v j a) = openAt v j (openAt u i a) := by
  induction a generalizing i j with
  | atom => rfl
  | ref r =>
    by_cases x : r = i
    · subst r
      simp [openAt,e.symm,(Ty.unchanged (u := v) (Ty.weaken c (Nat.zero_le j))).1]
    by_cases y : r = j
    · subst r
      simp [openAt,e,(Ty.unchanged (u := u) (Ty.weaken g (Nat.zero_le i))).1]
    simp [openAt,Ne.symm x,Ne.symm y]
  | arr _ _ h l => simp only [openAt,h e,l e]
  | all _ ih => exact congrArg Ty.all (ih (by omega : i+1 ≠ j+1))

end FrontierResearch.TailDemand
