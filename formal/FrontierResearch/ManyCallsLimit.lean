import FrontierResearch.ManyCallsAfter

namespace FrontierResearch.ManyCalls
open Term Ty Word Difference Switch Hide

theorem cycleNoLoops (pos : 1 ≤ m) : ∀ e ∈ cycle m, e.1 ≠ e.2 := by
  intro e h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  simp only [arc]
  split <;> omega

/-- For a single fixed receiver, compatibility of all lists up to m
entries does not force compatibility of m+1 entries. -/
theorem family (pos : 1 ≤ n) (l : n ≤ k+1) (m : Nat) :
    ¬ Joint n (probe (m+1) k) (cycle m) (entry (m+1)) ∧
      ∀ g : Graph, g ⊆ cycle m → g.length ≤ m →
        Joint n (probe (m+1) k) g (entry (m+1)) := by
  refine ⟨fun ok => impossible m (quiet (fitsCycle m) l ok).balanced,?_⟩
  intro g sub lt
  exact (jointIff pos (fun e h => fitsCycle m e (sub h))).mpr (.inr (opening sub lt).quiet)

/-- A single redex still witnesses this obstruction. Every positive
number of ordinary steps loses it, even if the new order is zero. -/
theorem unbounded (pos : 1 ≤ n) (l : n ≤ k+1) (p : 1 ≤ m) :
    Scoped 0 (test (m+1) k (cycle m)) ∧
    ¬ Typable n (test (m+1) k (cycle m)) ∧
    (∀ j u, Steps (j+1) (test (m+1) k (cycle m)) u → Typable 0 u) ∧
    (∀ g : Graph, g ⊆ cycle m → g.length ≤ m → Typable n (test (m+1) k g)) := by
  refine ⟨(singleRedex k (fitsCycle m)).1,
    fun ok => (family pos l m).1 (requireJoint (fitsCycle m) l ok),?_,?_⟩
  · intro j u h
    cases h with
    | cons e w => exact (strictZero (fitsCycle m) (cycleNoLoops p) e).steps w
  · intro g sub lt
    exact upper pos (fun e h => fitsCycle m e (sub h)) (.inr (opening sub lt))

theorem controls :
    Typable 2 (test 0 1 []) ∧
    ¬ Typable 2 (test 3 1 (cycle 2)) ∧
    (∀ g : Graph, g ⊆ cycle 2 → g.length ≤ 2 → Typable 2 (test 3 1 g)) ∧
    (∀ j u, Steps (j+1) (test 3 1 (cycle 2)) u → Typable 0 u) ∧
    Typable 3 (test 3 1 (cycle 2)) := by
  obtain ⟨_,a,b,c⟩ := unbounded (n := 2) (k := 1) (m := 2) (by decide) (by decide) (by decide)
  exact ⟨upper (by decide) (empty 0) (.inr ⟨id,by simp⟩),a,c,b,
    upper (by decide) (fitsCycle 2) (.inl (by decide))⟩

end FrontierResearch.ManyCalls
