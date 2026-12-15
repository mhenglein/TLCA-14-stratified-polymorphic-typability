import FrontierResearch.OverlayGraph
import FrontierResearch.DifferenceWalk

namespace FrontierResearch.Overlay
open Term Ty JointSupply Difference

def arcTerm (e : Nat × Nat) := useAt e.1 (.var e.2)

theorem asRow (g : Difference.Graph) :
    row (g.map arcTerm) = .lam (emit g) := by
  unfold row
  congr 1
  induction g with
  | nil => rfl
  | cons e g ih => rw [List.map_cons,List.foldr_cons,ih]; rfl

theorem walk (pos : 2 ≤ n) (l : n ≤ k+1)
    (s : Prep n w (Word.give m t (fun _ => first k))) (b : Tree n m t ts)
    (e : Expand n m ts (g.map arcTerm)) (p : Fits m g) :
    Typable n w ↔ Difference.Quiet g := by
  have z : ∀ i, i < m → Long n ((fun _ : Nat => first k) i) :=
    fun i _ => ⟨_,0,l,.nil⟩
  refine (s.sound .hole).trans ?_
  change Typable n (Word.give m t _) ↔ _
  rw [b.flatten pos,exchange pos e z,asRow]
  exact (criterion (k := k) (by omega) p).trans (or_iff_right (by omega))

def forked (k i : Nat) :=
  Word.give 3 (gate k
    (wrap 3 (row [useAt 0 (gate k (.var 1) (.var 2))]))
    (wrap 3 (row [useAt i (.var 2)]))) (fun _ => first k)

theorem exampleIff (pos : 2 ≤ n) (l : n ≤ k+1) (h : i < 3) :
    Typable n (forked k i) ↔ Difference.Quiet [(0,1),(0,2),(i,2)] := by
  apply walk (g := [(0,1),(0,2),(i,2)]) (m := 3) pos l .same
    (.join l (.single _ _ [useAt 0 (gate k (.var 1) (.var 2))]) (.single _ _ [useAt i (.var 2)]))
  · exact .fork (i := 0) (by decide) (.join l (.one (t := .var 1)) (.one (t := .var 2)))
      (.keep .done)
  · intro e he
    simp at he
    rcases he with rfl | rfl | rfl <;> simp [h]

theorem examplePair (pos : 2 ≤ n) (l : n ≤ k+1) :
    Typable n (forked k 0) ∧ ¬ Typable n (forked k 1) := by
  rw [exampleIff pos l (by decide),exampleIff pos l (by decide)]
  constructor
  · apply Balanced.quiet
    refine ⟨fun i => if i = 0 then 1 else 0,?_⟩
    intro e h
    simp at h
    rcases h with rfl | rfl <;> rfl
  · intro q
    obtain ⟨a,x⟩ := q.balanced
    have e : a 0 = a 1 + 1 := x (0,1) (by simp)
    have f : a 0 = a 2 + 1 := x (0,2) (by simp)
    have g : a 1 = a 2 + 1 := x (1,2) (by simp)
    omega

/-- The earlier one-delay failure survives joining two complete rows. -/
theorem delayLimit (d : Nat) :
    Compiled (d+1) 4 (Sharp.terms d) (Sharp.graphs d) ∧
    Typable (d+4) (Word.give 4
      (gate (d+3) (wrap 4 (row (Sharp.terms d))) (wrap 4 (row [])))
      (fun i => first (Sharp.seeds d i))) ∧ ¬ test (d+4) (Sharp.seeds d) (Sharp.graphs d) := by
  have b := Tree.join (n := d+4) (k := d+3) (by omega) (.single _ 4 (Sharp.terms d)) (.single _ _ [])
  refine ⟨Sharp.candidate d,(b.flatten (by omega) _).mpr ?_,Sharp.rejects d⟩
  rw [List.append_nil]
  exact Sharp.accepted d

end FrontierResearch.Overlay
