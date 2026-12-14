import FrontierResearch.MixedBuildCompare

namespace FrontierResearch.MixedBuild
open Ty SpineBound MixedLower

theorem delayed {a : Row} (l : j ≤ a.height)
    (d : Deriv (p+2) Γ (.var i) (form p (a.drop j))) (c : Clean (.scope 0) Γ) :
    Deriv (p+2) Γ (delay i j) (form p a) := by
  induction j generalizing Γ i a with
  | zero => rwa [Row.zero] at d
  | succ j ih =>
    rw [delay]
    apply introduce (by omega)
    intro x
    apply ih (by simp only [Row.drop]; omega) _ (List.forall_mem_cons.mpr
      ⟨pickClosed _ (x := .atom x) True.intro,c⟩)
    rw [Row.twice,Nat.add_comm 1]
    exact d.shift c

theorem supply (g : Valid (p+2) a) (z : a.hit 0 k) :
    Deriv (p+2) [] (first k) (form p (row p a)) := by
  have r := (g.room 0 k z).2
  rw [first]
  apply introduce (by rw [height]; omega)
  intro x
  have c := pickClosed ((row p a).slot 0) (x := .atom x) True.intro
  apply delayed (by rw [shift,height]; simp only [Series.drop]; omega) _
    (List.forall_mem_cons.mpr ⟨c,by simp⟩)
  rw [Row.twice,shift,Nat.add_comm 1]
  by_cases h : a.long 0
  · rw [copy p g z h,Nat.zero_add]
    exact .var rfl
  · rw [short p g z h]
    exact fromLeaf (.var rfl) (by omega) (valid ..)

theorem dropValid (g : Valid n a) (i : Nat) : Valid n (a.drop i) := by
  constructor
  · intro d k h
    obtain ⟨l,m⟩ := g.room (i+d) k h
    exact ⟨l,by simp only [Series.drop]; omega⟩
  · intro d k j
    exact g.same (i+d) k j

end FrontierResearch.MixedBuild
