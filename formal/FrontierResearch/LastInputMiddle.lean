import FrontierResearch.LastInputBound

namespace FrontierResearch.LastInput
open Span Span.Tree Reserve

theorem padEnough (k d) (h : Fin m → Nat) (i : Fin m) :
    (pad d (.slot i)).Enough k h ∧ (pad d (.slot i)).lengthAt k h = h i + d := by
  induction d with
  | zero => exact ⟨True.intro,rfl⟩
  | succ d ih =>
    refine ⟨ih.1,?_⟩
    rw [← Nat.add_assoc,← ih.2]
    simp [lengthAt,pad,result,Nat.add_assoc]

/-- Until the last input the lengths in the call lie strictly
between the heights of x and y. -/
theorem middle {t : Tail m} {h : Fin m → Nat} {x y : Fin m}
    (s : h y = h x + (p+1))
    (a : (join (.slot y) t.start).Enough (p+1) (clear h x y)) (l : j ≤ p) :
    let f := t.feed j (.join (.slot y) t.start)
    f.Enough (p+1) (clear h x y) ∧ f.lengthAt (p+1) (clear h x y) = h x + (p-j) := by
  induction j with
  | zero =>
    have w := step a
    change _ + 1 = clear h x y y at w
    rw [keepHigh (Nat.le_refl _),s] at w
    exact ⟨a,Nat.succ.inj w⟩
  | succ j ih =>
    obtain ⟨b,z⟩ := ih (by omega)
    have e : (t.feed (j+1) (.join (.slot y) t.start)).Enough (p+1) (clear h x y) := by
      refine ⟨b,(padEnough _ _ _ _).1,?_⟩
      intro q
      rw [z] at q
      exact (gap (by omega) (by omega) q).elim
    refine ⟨e,?_⟩
    have w := step e
    rw [z] at w
    rw [Tail.feed]
    omega

theorem tailReady {t : Tail m} {h : Fin m → Nat} {x y : Fin m}
    (s : h y = h x + (p+1)) (v : t.ok)
    (a : (join (.slot y) t.start).Fits (p+1) h)
    (b : (join (.slot x) t.last).Fits (p+1) h) :
    (t.long p y).Enough (p+1) (clear h x y) := by
  have r : h y = t.start.lengthAt (p+1) h + (p+2) := a.2.2 rfl
  have q : h x = t.last.lengthAt (p+1) h + (p+2) := b.2.2 rfl
  obtain ⟨u,e⟩ := lowerEnd v.1 a.2.1 (x := x) (by omega) y
  obtain ⟨w,f⟩ := lowerEnd v.2 b.2.1 (x := x) (by omega) y
  have d : (join (.slot y) t.start).Enough (p+1) (clear h x y) := by
    refine ⟨True.intro,u,fun _ => ?_⟩
    change clear h x y y = _
    rw [keepHigh (Nat.le_refl _),e]
    exact r
  obtain ⟨g,z⟩ := middle (t := t) s d (Nat.le_refl p)
  refine ⟨g,w,fun _ => ?_⟩
  rw [z,f,Nat.sub_self,Nat.add_zero]
  exact q

end FrontierResearch.LastInput
