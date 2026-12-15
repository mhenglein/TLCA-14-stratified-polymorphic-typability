import FrontierResearch.CopiesChainBuild
import FrontierResearch.CopiesChainRead

namespace FrontierResearch.Copies
open Ty Term Overlay

theorem buildGroup {S : Fin m → Prop} {cs : List (Fin m)}
    (pos : 2 ≤ k+1) (c : Clean (.scope 0) Γ) (h : Γ[m]? = some bottom)
    (env : ∀ i : Fin m, Γ[i.val]? = some (atSlot k (S i)))
    (hit : ∃ i ∈ cs, S i) : Pass k Γ (groupTest k cs) := by
  have l := longClosed k
  have g := List.forall_mem_cons.mpr ⟨l,c⟩
  obtain ⟨_,w⟩ := buildChain (d := 0) (v := longType k) (S := S) (cs := cs)
    pos g h env rfl (.inr ⟨rfl,hit⟩)
  exact ⟨_,.app (.lam l w) (dummyAt _ _ h clBottom)⟩

theorem buildConflict {S : Fin m → Prop} {e : Fin m × Fin m}
    (pos : 2 ≤ k+1) (h : Γ[m]? = some bottom)
    (env : ∀ i : Fin m, Γ[i.val]? = some (atSlot k (S i)))
    (ok : S e.1 → ¬ S e.2) : Pass k Γ (conflictTest e) := by
  have small : Deriv (k+1) Γ (.var m) (shortType k) :=
    fromLeaf (.var h) (by omega) (shortClosed k)
  by_cases head : S e.2
  · have no := mt ok (fun ne => ne head)
    exact ⟨_,.app (useChange (env _) head)
      (.app (useSame pos (env _) no (shortClosed k)) small)⟩
  · refine ⟨_,.app (useSame pos (env _) head (longClosed k)) ?_⟩
    by_cases inner : S e.1
    · exact .app (useChange (env _) inner) small
    · exact .app (useSame pos (env _) inner (longClosed k)) (extendShort small)

/-- A single assignment for the entire row, including repeated slots. -/
theorem buildHit {cs : List (List (Fin m))} {es : List (Fin m × Fin m)}
    (pos : 2 ≤ k+1) (h : IndependentHit cs es) : Typable (k+1) (hitTerm k cs es) := by
  obtain ⟨S,hits,free⟩ := h
  let p (i : Nat) := atSlot k (∃ j : Fin m, j.val = i ∧ S j)
  have cp : ∀ i, i < m → Closed (p i) := fun _ _ => slotClosed _ _
  have c : Clean (.scope 0) (Word.env m p [bottom]) := by
    intro a w
    rcases List.mem_append.mp w with u | u
    · obtain ⟨i,r,rfl⟩ := List.mem_map.mp u
      exact cp i (List.mem_range.mp r)
    · obtain rfl := List.mem_singleton.mp u
      exact clBottom
  have o : (Word.env m p [bottom])[m]? = some bottom := by
    rw [Word.env,List.getElem?_append_right (by simp)]
    simp
  have env : ∀ i : Fin m, (Word.env m p [bottom])[i.val]? = some (atSlot k (S i)) := by
    intro i
    rw [Word.lookup i.isLt]
    simp [p,Fin.val_inj]
  have want : Wants (k+1) (Word.env m p [bottom]) (requests k cs es) := by
    rw [Wants,requests,List.forall_mem_append,List.forall_mem_map,List.forall_mem_map]
    exact ⟨fun s hs => buildGroup pos c o env (hits s hs),
      fun e he => buildConflict pos o env (free e he)⟩
  have whole := Word.abstractAll cp (buildRow pos c want)
  refine ⟨[],_,by simp [Clean],.lam clBottom (Word.supply whole ?_)⟩
  exact fun _ _ => slotType _ _ _

theorem hitExact (pos : 2 ≤ k+1) (cs : List (List (Fin m))) (es : List (Fin m × Fin m)) :
    Typable (k+1) (hitTerm k cs es) ↔ IndependentHit cs es :=
  ⟨readHit,buildHit pos⟩

end FrontierResearch.Copies
