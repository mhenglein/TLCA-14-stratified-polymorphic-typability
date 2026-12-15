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

/-- A row with no prescribed result works even at order zero. Give the
fresh head an ordinary arrow chain accepting the entries in row order. -/
theorem rowAtAny (c : Clean (.scope 0) Γ) (w : Wants n Γ ts) :
    ∃ b, Deriv n Γ (row ts) b := by
  have go (z : Ty) (cz : Closed z) :
      ∃ a, Closed a ∧ Deriv n (a::Γ)
        (ts.foldr (fun t f => Term.app f t.shift) (.var 0)) z := by
    induction ts generalizing z with
    | nil => exact ⟨z,cz,.var rfl⟩
    | cons t ts ih =>
      obtain ⟨⟨b,x⟩,h⟩ := List.forall_mem_cons.mp w
      obtain ⟨a,ca,y⟩ := ih h (.arr b z) ⟨x.closed c,cz⟩
      exact ⟨a,ca,.app y (x.shift c)⟩
  obtain ⟨a,ca,y⟩ := go (.atom 0) True.intro
  exact ⟨_,.lam ca y⟩

/-- The same block assembly at every test order, independent of k. -/
theorem assemble {cs : List (List (Fin m))} {es : List (Fin m × Fin m)}
    (p : Nat → Ty) (supply : ∀ i Γ, Deriv n Γ ident (p i))
    (entries : ∀ Γ, Clean (.scope 0) Γ → Γ[m]? = some bottom →
      (∀ i : Fin m, Γ[i.val]? = some (p i.val)) → Wants n Γ (requests k cs es)) :
    Typable n (hitTerm k cs es) := by
  have cp : ∀ i, i < m → Closed (p i) := fun i _ =>
    (supply i []).closed (by simp [Clean])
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
  obtain ⟨_,rowProof⟩ := rowAtAny c (entries _ c o (fun i => Word.lookup i.isLt))
  refine ⟨[],_,by simp [Clean],.lam clBottom (Word.supply (Word.abstractAll cp rowProof) ?_)⟩
  exact fun i _ => supply i _

/-- A single assignment for the entire row, including repeated slots. -/
theorem buildHit {cs : List (List (Fin m))} {es : List (Fin m × Fin m)}
    (pos : 2 ≤ k+1) (h : IndependentHit cs es) : Typable (k+1) (hitTerm k cs es) := by
  obtain ⟨S,hits,free⟩ := h
  let p (i : Nat) := atSlot k (∃ j : Fin m, j.val = i ∧ S j)
  apply assemble p (fun _ _ => slotType _ _ _)
  intro Γ c o get
  have env : ∀ i : Fin m, Γ[i.val]? = some (atSlot k (S i)) := by
    intro i
    simpa [p,Fin.val_inj] using get i
  rw [Wants,requests,List.forall_mem_append,List.forall_mem_map,List.forall_mem_map]
  exact ⟨fun s hs => buildGroup pos c o env (hits s hs),
    fun e he => buildConflict pos o env (free e he)⟩

theorem hitExact (pos : 2 ≤ k+1) (cs : List (List (Fin m))) (es : List (Fin m × Fin m)) :
    Typable (k+1) (hitTerm k cs es) ↔ IndependentHit cs es :=
  ⟨readHit,buildHit pos⟩

end FrontierResearch.Copies
