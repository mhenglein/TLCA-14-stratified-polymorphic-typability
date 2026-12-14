import FrontierResearch.MixedLockDepth

namespace FrontierResearch.MixedLock
open Term Ty Span Shell

/-- Opening the outer binder cannot change the selected domain.
The other binders on the path are still included in `field`. -/
theorem rigid (l : n ≤ k+1) (t : Trim n (.all b))
    (v : Deriv n [] (hold d (first k)) (.all b)) (u : Ty) :
    field d (openAt u 0 b) = field d b := by
  obtain ⟨y,f⟩ := pickFresh [b]
  have e := Batch.closeAfterOpen (d := 0) b (f b List.mem_cons_self)
  have ca : Closed (.atom y) := True.intro
  have tr : Trim n (.atom y) := True.intro
  have w := Deriv.inst v t.1.2 ca
  have c := w.closed (by simp [Clean])
  have le : depth y (openAt (.atom y) 0 b) ≤ n := by
    rw [← Ty.levelClose c,e]
    exact t.1.2
  have z := (inversion l (t.2.openAt ca tr) w).1 y
  have h : depth y (field d (openAt (.atom y) 0 b)) = 0 :=
    Classical.byContradiction fun q => Nat.not_lt.mpr le (z q)
  rw [← Ty.levelClose (well c d),← closes,e] at h
  have a := Grow.exposed (.refl _) v (by simp [Clean])
  rw [TailDemand.arityHeld,rightLen] at a
  rw [opens _ (by omega),noHit _ _ h]

/-- Two projections sharing the same long position must have the same arity. -/
theorem unique (l : n ≤ k+1) (r : n ≤ j+1) (t : Trim n b)
    (v : Deriv n [] (hold d (first k)) b)
    (w : Deriv n [] (hold d (first j)) b)
    (p : n ≤ (field d b).rightLen) : k = j := by
  have := (inversion l t v).2 p
  have := (inversion r t w).2 p
  omega

end FrontierResearch.MixedLock
