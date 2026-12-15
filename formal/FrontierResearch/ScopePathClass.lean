import FrontierResearch.ScopePathBuild

namespace FrontierResearch.ScopePath
open Ty Term Only Relay Switch Overlay Hide Crossing Shell

theorem closedOut (p : Path u w b t) (cl : Scoped 0 t) : Scoped 0 (.app (.lam b) u) := by
  induction p with
  | hole => exact ⟨Nat.zero_lt_one,cl⟩
  | fn _ ih =>
    have q := ih cl.1
    exact ⟨⟨q.1,cl.2.ren (by simp)⟩,q.2⟩
  | arg _ ih =>
    have q := ih cl.2
    exact ⟨⟨cl.1.ren (by simp),q.1⟩,q.2⟩

/-- A single closed pair serves all the orders in the interval at once. -/
theorem family (w : List Dir) (s k : Nat) (d : Dir) (t : Term) :
    Scoped 0 (inside w s k t) ∧ Scoped 0 (pulled w s k d t) ∧
    ∀ n, 2 ≤ n → Typable n (inside w s k t) ∧
      (n ≤ s+1 → (Typable n (pulled w s k d t) ↔ Typable n t)) := by
  have c : Scoped 0 (inside w s k t) :=
    (scopedIff _).mpr (enough (insideYes (n := 2) (by decide) w s k t))
  exact ⟨c,closedOut (witnessPath w s k d t) c,fun _ pos =>
    ⟨⟨[],_,clearEnv,insideYes pos w s k t⟩,fun lo => pulledIff pos lo w k d t⟩⟩

theorem directTail (d : Direct w) (ne : w ≠ []) :
    ∃ k l, w = List.replicate k Dir.fn ++ [l] := by
  induction d with
  | here => contradiction
  | one => exact ⟨0,.arg,rfl⟩
  | @push w _ ih =>
    by_cases h : w = []
    · subst w; exact ⟨0,.fn,rfl⟩
    obtain ⟨k,l,rfl⟩ := ih h
    exact ⟨k+1,l,by rw [List.replicate_succ,List.cons_append]⟩

theorem splitWord (h : ¬ Direct w) : ∃ p k d, w = word p k d := by
  induction w with
  | nil => exact (h .here).elim
  | cons x w ih =>
    by_cases b : Direct w
    · cases x with
      | fn => exact (h (.push b)).elim
      | arg =>
        obtain ⟨k,d,rfl⟩ := directTail b (by intro e; subst w; exact h .one)
        exact ⟨[],k,d,rfl⟩
    · obtain ⟨p,k,d,rfl⟩ := ih b
      exact ⟨x::p,k,d,rfl⟩

theorem transfer (h : ¬ Direct w) (s : Nat) (t : Term) :
    ∃ u b r, Path u w b r ∧ Scoped 0 r ∧ Scoped 0 (.app (.lam b) u) ∧
      ∀ n, 2 ≤ n → Typable n r ∧
        (n ≤ s+1 → (Typable n (.app (.lam b) u) ↔ Typable n t)) := by
  obtain ⟨p,k,d,rfl⟩ := splitWord h
  exact ⟨_,_,_,witnessPath p s k d t,family p s k d t⟩

/-- It suffices to consider closed redexes even for the necessary direction. -/
def SafeClosed (n : Nat) (w : List Dir) :=
  ∀ ⦃u b t⦄, Path u w b t → Scoped 0 t → Scoped 0 (.app (.lam b) u) →
    (Typable n (.app (.lam b) u) ↔ Typable n t)

theorem closedCriterion (pos : 2 ≤ n) : SafeClosed n w ↔ Direct w := by
  refine ⟨fun h => ?_,fun d _ _ _ p _ _ => directSafe n d p .hole⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,_,_,path,c,e,r⟩ := transfer bad (n-1) (.app dup dup)
  obtain ⟨y,f⟩ := r n pos
  exact noLoop n ((f (by omega)).mp ((h path c e).mpr y))

theorem classification (pos : 2 ≤ n) : Safe n w ↔ Direct w :=
  ⟨fun h => (closedCriterion pos).mp (fun _ _ _ p _ _ => h p),fun d _ _ _ p => directSafe n d p .hole⟩

theorem contextual (pos : 2 ≤ n) : SafeInContext n w ↔ Direct w :=
  ⟨fun h => (classification pos).mp (fun _ _ _ p => h p .hole),directSafe n⟩

theorem boundary (d : Dir) :
    Typable 2 (inside [] 1 0 (.app dup dup)) ∧
    ¬ Typable 2 (pulled [] 1 0 d (.app dup dup)) ∧
    Typable 2 (pulled [.fn,.arg] 1 1 d ident) ∧
    SafeInContext 2 [.fn,.fn,.arg] := by
  have pos : 2 ≤ 2 := Nat.le_refl _
  have no := pulledIff (s := 1) pos pos [] 0 d (.app dup dup)
  exact ⟨⟨[],_,clearEnv,insideYes pos _ _ _ _⟩,fun h => noLoop 2 (no.mp h),
    (pulledIff (s := 1) pos pos _ _ _ _).mpr ⟨[],_,clearEnv,identityType 2⟩,
    directSafe _ (.push (.push .one))⟩

end FrontierResearch.ScopePath
