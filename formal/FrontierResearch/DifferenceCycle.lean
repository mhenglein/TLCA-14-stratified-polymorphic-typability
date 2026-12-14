import FrontierResearch.DifferenceWalk

namespace FrontierResearch.Difference

/-- The cycle with vertices 0 through m, including a loop at m=0. -/
def arc (m i : Nat) := (i, if i = m then 0 else i+1)
def cycle (m : Nat) : Graph := (List.range (m+1)).map (arc m)

theorem arcs (le : i ≤ m) : arc m i ∈ cycle m :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le le),rfl⟩

theorem fitsCycle (m : Nat) : Fits (m+1) (cycle m) := by
  intro e p
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp p
  have := List.mem_range.mp hi
  simp only [arc]; split <;> omega

theorem impossible (m : Nat) : ¬ Balanced (cycle m) := by
  rintro ⟨h,p⟩
  have s (i : Nat) (hi : i ≤ m) : h 0 = h i + i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := p _ (arcs (show i ≤ m by omega))
      simp [arc,show i ≠ m by omega] at e
      have := ih (by omega)
      omega
  have v := p _ (arcs (Nat.le_refl m))
  simp [arc] at v
  have := s m (Nat.le_refl _)
  omega

/-- Omitting a single call permits a cut just after the
missing edge. Reordering and repeating other calls is harmless. -/
theorem opening (sub : g ⊆ cycle m) (lt : g.length ≤ m) : Balanced g := by
  have gap : ∃ j, j ≤ m ∧ arc m j ∉ g := by
    apply Classical.byContradiction
    intro no
    have h : List.range (m+1) ⊆ g.map Prod.fst := by
      intro i hi
      have e : arc m i ∈ g := Classical.byContradiction fun z =>
        no ⟨i,Nat.le_of_lt_succ (List.mem_range.mp hi),z⟩
      exact List.mem_map.mpr ⟨_,e,rfl⟩
    have := List.nodup_range.length_le_of_subset h
    simp at this
    omega
  obtain ⟨j,hj,missing⟩ := gap
  refine ⟨fun i => if i ≤ j then j-i else m+1+j-i,?_⟩
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (sub he)
  have lt := List.mem_range.mp hi
  have ne : i ≠ j := fun z => missing (z ▸ he)
  simp only [arc]
  by_cases z : i = m
  · subst i
    simp [show ¬m ≤ j by omega]
    omega
  by_cases l : i < j
  · simp [z,Nat.le_of_lt l,Nat.succ_le_of_lt l]
    omega
  · simp [z,show ¬ i ≤ j by omega,show ¬i+1 ≤ j by omega]
    omega

theorem unbounded (pos : 1 ≤ n) (le : n ≤ k+1) (m : Nat) :
    ¬ Typable n (program (m+1) k (cycle m)) ∧
      ∀ g : Graph, g ⊆ cycle m → g.length ≤ m → Typable n (program (m+1) k g) := by
  refine ⟨fun z => impossible m (required (fitsCycle _) le z),?_⟩
  intro g sub lt
  exact (exact pos (fun e h => fitsCycle m e (sub h))).mpr (.inr (opening sub lt))

/-- The triangle is oriented from smaller to larger indices.
The two routes from zero to two have different lengths. -/
def triangle : Graph := [(0,1),(1,2),(0,2)]

theorem shortcut (pos : 1 ≤ n) :
    Typable n (program 3 k triangle) ↔ k+2 ≤ n := by
  have fit : Fits 3 triangle := by
    intro e h
    simp [triangle] at h
    rcases h with rfl | rfl | rfl <;> decide
  have bad : ¬ Quiet triangle := by
    intro h
    have w : Walk triangle 0 0 ((1+1)+ -1) :=
      .join (.join (.call (by decide : (0,1) ∈ triangle)) (.call (by decide : (1,2) ∈ triangle)))
        (.rev (.call (by decide)))
    have := h _ _ w
    omega
  exact (criterion pos fit).trans (or_iff_left bad)

theorem small : Typable 2 (program 0 1 []) ∧
    Typable 2 (program 3 1 [(0,1),(1,2)]) ∧
    ¬ Typable 2 (program 3 1 triangle) ∧ Typable 3 (program 3 1 triangle) := by
  have e : Fits 0 [] := by intro _ h; cases h
  refine ⟨(exact (by decide) e).mpr (.inr ⟨id,by simp⟩),?_,?_,(shortcut (by decide)).mpr (by decide)⟩
  · apply (unbounded (n := 2) (k := 1) (by decide) (by decide) 2).2 _ _ (by decide)
    intro e h
    simp at h
    rcases h with rfl | rfl <;> decide
  · rw [shortcut (by decide)]
    decide

/-- Take any list of witnessed calls in a block of any reduct.
Even if no single reduct contains all these calls, the signed
test still cannot see an unbalanced closed walk. -/
theorem audit (s : Steps k f y) (b : Inside (Word.give m (wrap m t) u) y)
    (p : Fits m g) (w : ∀ e ∈ g, Long n (u e.1) ∧ Long n (u e.2) ∧ Call e.1 e.2 t)
    (d : Typable n f) : Quiet g := by
  obtain ⟨h,ok⟩ := observed s b d
  refine Balanced.quiet ⟨h,?_⟩
  intro e k
  obtain ⟨l,r,c⟩ := w e k
  exact ok _ _ (p _ k).1 (p _ k).2 l r c

end FrontierResearch.Difference
