import FrontierResearch.OverlapUse

namespace FrontierResearch.Overlap
open Term Ty

/-- On trimmed data, pruning only shifts the names of free atoms. -/
theorem undoShift (h : Trim n a) :
    (prune n some a).sub (fun i => .atom i.pred) = a := by
  induction a with
  | atom | ref => rfl
  | arr _ _ l r => rw [prune,sub,l h.1,r h.2]
  | all t ih =>
    have e : live n t = true := decide_eq_true h.1
    rw [prune,if_pos e,liftSome,sub,ih h.2]

theorem undoEnv (g : TrimEnv n Γ) :
    (pruneEnv n Γ).map (sub fun i => .atom i.pred) = Γ := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    obtain ⟨t,h⟩ := List.forall_mem_cons.mp g
    rw [pruneEnv,List.map_cons,List.map_cons,undoShift t,ih h]

/-- No change to the interface of a trimmed judgement is necessary
to cancel detours, even when its internal derivation is unrestricted. -/
theorem stable (c : Clean (.scope 0) Γ) (g : TrimEnv n Γ)
    (h : Trim n a) (w : Deriv n Γ t a) : ∃ p, Reduced n Γ t a p := by
  obtain ⟨p,s⟩ := normalize w c
  have v := s.replace (σ := fun i => .atom i.pred)
    (fun _ => ⟨True.intro,True.intro⟩)
  rw [undoShift h,undoEnv g] at v
  exact ⟨p,v⟩

theorem run (c : Clean (.scope 0) Γ) (g : TrimEnv n Γ)
    (w : Reduced n Γ t a p) (s : Steps j t u) : ∃ q, Reduced n Γ u a q := by
  induction s generalizing p with
  | nil => exact ⟨_,w⟩
  | cons step _ ih =>
    obtain ⟨_,v⟩ := stable c g (w.trim g) (w.contract c step)
    exact ih v

end FrontierResearch.Overlap
