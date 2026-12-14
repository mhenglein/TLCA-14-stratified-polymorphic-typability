import FrontierResearch.MixedLowerWitness

namespace FrontierResearch.MixedLower
open Term Ty Span Shell MixedLock

/-- If a parameter returns after j unused abstractions, skip those
positions in its result. All arities transfer in the same comparison. -/
theorem returns (p : Delay i j t) (d : Reduced n Γ t b q) (e : Γ[i]? = some a)
    (z : n ≤ a.rightLen) (c : Clean (.scope 0) Γ) (g : TrimEnv n Γ) :
    Link n (witness n a) ((witness n b).drop j) := by
  induction d generalizing i j with
  | var v =>
    cases p
    rw [v] at e
    cases e
    rw [Series.zero]
    exact Link.refl _ _
  | app => cases p
  | lam cx tx w ih =>
    cases p with
    | later h =>
      rw [Nat.add_comm _ 1,← Series.twice,
        arrow ((Deriv.lam cx w.forget).closed c) ((Reduced.lam cx tx w).trim g)]
      exact ih h e (List.forall_mem_cons.mpr ⟨cx,c⟩) (List.forall_mem_cons.mpr ⟨tx,g⟩)
  | gen fr u w ih =>
    exact (ih p e c g).trans
      ((close (w.forget.closed c) ((Reduced.gen fr u w).trim g)).drop j)
  | inst w _ cu tu ih =>
    have h := delayed p w.forget e z
    rw [rightLen] at h
    exact (ih p e c g).trans
      ((opening (w.forget.closed c) (w.trim g) (by omega) cu tu).drop j)

theorem call (t : Trim n (.arr a b)) (z : n ≤ a.rightLen) :
    Call n (witness n (.arr a b)) (witness n a) := by
  rintro k ⟨_,h⟩
  change Deriv n [] (first k) (.arr a b) at h
  have c := h.closed (by simp [Clean])
  obtain ⟨_,v⟩ := Overlap.stable (by simp [Clean]) (by simp [TrimEnv]) t h
  obtain ⟨_,w⟩ := Relay.bodyAt v
  refine ⟨z,?_⟩
  rw [Nat.add_comm _ 1,← Series.twice,arrow c t]
  exact returns (delaySpec ..) w rfl z (List.forall_mem_cons.mpr ⟨c.1,by simp⟩)
    (List.forall_mem_cons.mpr ⟨t.1,by simp⟩)

end FrontierResearch.MixedLower
