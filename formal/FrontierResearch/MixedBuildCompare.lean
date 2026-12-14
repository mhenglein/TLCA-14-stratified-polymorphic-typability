import FrontierResearch.MixedBuildRoute

namespace FrontierResearch.MixedBuild
open Ty SpineBound MixedLower

theorem empty (p) (a : Series) (e : ¬ ∃ k, a.hit d k) :
    (row p a).slot d = none := by
  rw [row,make]
  simp [actionEmpty a e]

theorem short (p) (g : Valid n a) (h : a.hit d k) (z : ¬ a.long d) :
    (row p a).slot d = some ⟨bottom,Nat.zero_lt_one⟩ := by
  have l := (g.room d k h).2
  rw [row,make]
  simp [actionAt g h,z,show d < a.height by omega]

theorem copy (p) (g : Valid n a) (h : a.hit d k) (z : a.long d) :
    (row p a).slot d =
      some ⟨form p (row p (a.drop (d+(k+1)))),valid ..⟩ := by
  have l := (g.room d k h).2
  rw [row,make]
  simp [actionAt g h,z,show d < a.height by omega]
  rfl

theorem equalAfter (p) (g : Valid n a) (t : Valid n b) (l : Link n a b) (z : n ≤ d+1) :
    row p (a.drop d) = row p (b.drop d) := by
  have e : action (a.drop d) = action (b.drop d) := by
    funext i
    exact actionLate (d := d+i) g t l (by omega)
  unfold row
  rw [e]
  exact congrArg (fun j => make p j _) (congrArg (· - d) l.eq)

theorem keep (p) (g : Valid n a) (t : Valid n b) (l : Link n a b) (h : a.hit d k) :
    (row p a).slot d = (row p b).slot d := by
  have e := l.keep d k h
  have w := l.send d k h
  by_cases z : a.long d
  · have s := (g.room _ _ h).1
    rw [copy p g h z,copy p t w (e.mp z),equalAfter p g t l (by omega : n ≤ d+(k+1)+1)]
  · rw [short p g h z,short p t w (mt e.mpr z)]

theorem useLink (g : Valid (p+2) a) (t : Valid (p+2) b) (l : Link (p+2) a b)
    (v : Deriv (p+2) Γ u (form p (row p a))) :
    Deriv (p+2) Γ u (form p (row p b)) := by
  apply specialize v (by rw [height,height,l.eq]) _ (Nat.le_refl (p+1))
  · intro d h
    have e := equalAfter p g t l (by omega : p+2 ≤ d+1)
    rw [← shift,← shift] at e
    simpa [Row.drop] using congrArg (fun x : Row => x.slot 0) e
  · intro d x h
    by_cases z : ∃ k, a.hit d k
    · obtain ⟨k,w⟩ := z
      rwa [← keep p g t l w]
    · rw [empty _ _ z] at h
      cases h

end FrontierResearch.MixedBuild
