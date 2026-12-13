import FrontierResearch.Syntax
namespace FrontierResearch

theorem Ty.weaken {a : Ty} (h : a.ok (.scope d)) (le : d ≤ e) : a.ok (.scope e) := by
  induction a generalizing d e with
  | atom => trivial
  | ref => exact Nat.lt_of_lt_of_le h le
  | arr _ _ i j => exact ⟨i h.1 le, j h.2 le⟩
  | all _ i => exact i (d := d+1) h (Nat.succ_le_succ le)

theorem Ty.scopeClose {a : Ty} (h : a.ok (.scope d)) :
    (a.close x d).ok (.scope (d+1)) := by
  induction a generalizing d with
  | atom => simp only [close]; split <;> simp [ok, Guard.refOK, Guard.atomOK]
  | ref => exact Nat.lt_succ_of_lt h
  | arr _ _ i j => exact ⟨i h.1, j h.2⟩
  | all _ i => exact i (d := d+1) h

theorem Ty.scopeOpen {a : Ty} (h : a.ok (.scope (d+1))) (c : Closed u) :
    (Ty.openAt u d a).ok (.scope d) := by
  induction a generalizing d with
  | atom => trivial
  | ref i =>
    simp only [openAt]
    split
    · exact Ty.weaken c (Nat.zero_le _)
    · change i < d+1 at h
      change i < d
      omega
  | arr _ _ i j => exact ⟨i h.1, j h.2⟩
  | all _ i => exact i (d := d+1) h

theorem Deriv.closed (h : Deriv n Γ t a) (c : Clean (.scope 0) Γ) : Closed a := by
  induction h with
  | var e => exact c _ (List.mem_of_getElem? e)
  | lam a _ i =>
    refine ⟨a, i ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | u
    · exact a
    · exact c _ u
  | app _ _ i _ => exact (i c).2
  | gen _ _ i => exact Ty.scopeClose (i c)
  | inst _ _ u i => exact Ty.scopeOpen (i c) u

theorem Ty.unchanged {a : Ty} (h : a.ok (.scope d)) :
    Ty.openAt u d a = a ∧ a.level d = 0 := by
  induction a generalizing d with
  | atom => exact ⟨rfl, rfl⟩
  | ref i => simp [openAt, level, Nat.ne_of_gt (show i < d from h)]
  | arr _ _ i j => simp [openAt, level, (i h.1).1, (i h.1).2, (j h.2).1, (j h.2).2, forkCost]
  | all _ i => simp [openAt, level, (i (d := d+1) h).1, (i (d := d+1) h).2]

theorem Ty.noClose {a : Ty} (h : a.ok (.fresh x)) : a.close x d = a := by
  induction a generalizing d with
  | atom y => simp [close, show x ≠ y from h]
  | ref => rfl
  | arr _ _ i j => simp [close, i h.1, j h.2]
  | all _ i => simp [close, i h]

theorem Ty.zero {a : Ty} (h : a.ok (.scope (d+1))) (z : a.level d = 0) :
    a.ok (.scope d) := by
  induction a generalizing d with
  | atom => trivial
  | ref i =>
    change i < d + 1 at h
    simp [level] at z
    change i < d
    omega
  | arr _ _ i j =>
    simp [level, forkCost] at z
    exact ⟨i h.1 (by omega), j h.2 (by omega)⟩
  | all _ i => exact i (d := d+1) h z
end FrontierResearch
