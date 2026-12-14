import FrontierResearch.CutGrid

namespace FrontierResearch.Cut.Grid

variable (G : Grid w h d)

/-- Ask for each coordinate in turn. The region can return any column.
Only the requested answer continues a successful run. -/
def reader (b : Choice h d) : Outside (Fin w) (Option (List (Fin d))) where
  start := some (List.finRange d)
  move _ _ := False
  call x i k := ∃ z zs, x = some (z :: zs) ∧ G.row z = i ∧
    k = fun j => if j = G.code z (b z) then some zs else none
  accept x := x = some []

theorem dead (a b : Choice h d) : ¬ Success (G.region a) (G.reader b) (.home none) := by
  intro e
  cases e with
  | here p => cases p
  | before q _ =>
    cases q with
    | stay h => contradiction
    | visit h => obtain ⟨_,_,z,_⟩ := h; cases z

theorem through (a b : Choice h d) (xs : List (Fin d)) :
    Success (G.region a) (G.reader b) (.home (some xs)) ↔ ∀ i ∈ xs, a i = b i := by
  induction xs with
  | nil => exact iff_of_true (.here rfl) (by simp)
  | cons z zs ih =>
    rw [List.forall_mem_cons]
    constructor
    · intro h
      cases h with
      | here f => cases f
      | before p u =>
        cases p with
        | stay q => contradiction
        | visit q =>
          obtain ⟨x,xs,e,rfl,rfl⟩ := q
          cases e
          cases u with
          | there f => contradiction
          | before s r =>
            cases s with
            | inside g => contradiction
            | @reply _ j _ g =>
              by_cases v : j = G.code z (b z)
              · subst j
                simp only [↓reduceIte] at r
                exact ⟨G.matchAt a b z g,ih.mp r⟩
              · simp only [if_neg v] at r
                exact (G.dead a b r).elim
    · rintro ⟨e,t⟩
      refine .before (.visit (i := G.row z) (k := fun j =>
        if j = G.code z (b z) then some zs else none) ⟨z,zs,rfl,rfl,rfl⟩)
        (.before (.reply (j := G.code z (b z)) ⟨z,rfl,congrArg (G.code z) e⟩) ?_)
      simp only [↓reduceIte]
      exact ih.mpr t

theorem reads (a b : Choice h d) : May (G.region a) (G.reader b) ↔ a = b := by
  change Success _ _ (.home (some (List.finRange d))) ↔ _
  rw [G.through]
  exact ⟨fun z => funext fun i => z i (List.mem_finRange _),fun e _ _ => congrFun e _⟩

/-- Both observations attain the same order of growth, on exactly
the comparison family. The tests have no access to typing data. -/
theorem realizes (pos : 1 ≤ n) (le : n ≤ k+1) (t r : Nat)
    (a b : Choice 2 ((2*t)*t)) :
    (Terminates ((binary t).region a) ((binary t).inspector b) ↔
      Typable n (Pair.program r k a b)) ∧
    (May ((binary t).region a) ((binary t).reader b) ↔
      Typable n (Pair.program r k a b)) := by
  rw [safe, reads, Pair.padded pos,or_iff_right (by omega)]
  exact ⟨Iff.rfl,Iff.rfl⟩

end FrontierResearch.Cut.Grid
