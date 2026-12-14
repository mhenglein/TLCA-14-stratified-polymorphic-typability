import FrontierResearch.OverlapStable

namespace FrontierResearch.Overlap
open Term Ty Word Difference

def block (m : Nat) (u : Nat → Term) (b : Term) := give m (wrap m b) u

/-- One assignment for the original suppliers, including all their
free variables, kept unchanged during the observations. -/
structure Inputs (n m : Nat) (u : Nat → Term) (Γ : List Ty) (a : Nat → Ty) : Prop where
  clean : Clean (.scope 0) Γ
  trim : TrimEnv n Γ
  atSlot : ∀ i, i < m → ∃ q, Reduced n Γ (u i) (a i) q

theorem Inputs.close (v : Inputs n m u Γ a) : ∀ i, i < m → Closed (a i) := by
  intro i hi
  obtain ⟨_,d⟩ := v.atSlot i hi
  exact d.forget.closed v.clean

theorem Inputs.allClean (v : Inputs n m u Γ a) : Clean (.scope 0) (env m a Γ) := by
  intro b h
  rcases List.mem_append.mp h with l | r
  · obtain ⟨i,j,rfl⟩ := List.mem_map.mp l
    exact v.close _ (List.mem_range.mp j)
  · exact v.clean _ r

theorem Inputs.allTrim (v : Inputs n m u Γ a) : TrimEnv n (env m a Γ) := by
  intro b h
  rcases List.mem_append.mp h with l | r
  · obtain ⟨i,j,rfl⟩ := List.mem_map.mp l
    obtain ⟨_,d⟩ := v.atSlot i (List.mem_range.mp j)
    exact d.trim v.trim
  · exact v.trim _ r

theorem Inputs.pack (v : Inputs n m u Γ a) (d : Deriv n (env m a Γ) b z) :
    Typable n (block m u b) := by
  refine ⟨_,_,v.clean,supply (abstractAll v.close d) ?_⟩
  intro i h
  obtain ⟨_,w⟩ := v.atSlot i h
  exact w.forget

theorem unpack (w : Typable n (block m u b)) :
    ∃ Γ a z p, Inputs n m u Γ a ∧ Reduced n (env m a Γ) b z p := by
  obtain ⟨Γ,_,c,w⟩ := w
  obtain ⟨_,d⟩ := normalize w c
  obtain ⟨_,_,vs,f,r,e⟩ := extract d
  obtain ⟨z,_,v⟩ := r.under (pruneClean c) f
  let a (i : Nat) := vs[i]?.getD bottom
  have eq : (List.range m).map a = vs := by
    apply List.ext_getElem
    · simp [r.length]
    intro i _ hi
    simp [a,List.getElem?_eq_getElem hi]
  have s (i) (hi : i < m) : Deriv n (pruneEnv n Γ) (u i) (a i) := by
    obtain ⟨_,h,t⟩ := e i hi
    simpa [a,h] using t
  have clean : Clean (.scope 0) (vs ++ pruneEnv n Γ) := by
    unfold Clean
    refine List.forall_mem_append.mpr ⟨?_,pruneClean c⟩
    rw [← eq]
    intro t ht
    obtain ⟨_,hi,rfl⟩ := List.mem_map.mp ht
    exact (s _ (List.mem_range.mp hi)).closed (pruneClean c)
  obtain ⟨p,v'⟩ := normalize v.forget clean
  refine ⟨pruneEnv n (pruneEnv n Γ),prune n some ∘ a,prune n some z,p,
    ⟨pruneClean (pruneClean c),?_,?_⟩,?_⟩
  · intro y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact Ty.pruned _
  · exact fun i hi => normalize (s i hi) (pruneClean c)
  · rw [← eq] at v'
    simpa [env,pruneEnv,List.map_map] using v'

end FrontierResearch.Overlap
