import FrontierResearch.ColumnLimitRows

namespace FrontierResearch.Column
open Term

/-- Replacing a row pair may erase any disagreement. It cannot create
one at any eligible column. It may inspect the selector to choose the move. -/
def Mix (r s : Rows n h) := ∀ i, r.agree i → s.agree i

theorem mixSafe (pos : 2 ≤ n) (r s : Rows n h) :
    Mix r s ↔ ∀ i, Typable n (r.run i) → Typable n (s.run i) := by
  simp only [Mix,Rows.lookup pos]

/-- At a single column, either entry can be chosen independently twice.
This includes both exchanging the entries and making two equal copies. -/
theorem mixCopies {r s : Rows n h}
    (p : ∀ i : Fin h, s.u[i.val]? = r.u[i.val]? ∨ s.u[i.val]? = r.v[i.val]?)
    (q : ∀ i : Fin h, s.v[i.val]? = r.u[i.val]? ∨ s.v[i.val]? = r.v[i.val]?) : Mix r s := by
  intro i z
  unfold Rows.agree at *
  have l := p i
  have v := q i
  rw [z,or_self] at l v
  exact l.trans v.symm

/-- Each side of a failure test can use its exact whole syntax.
After leaving the root, even the joint restriction disappears. -/
structure Tests (k : Nat) where
  left : Fin k → Term → Prop
  right : Fin k → Term → Prop
  later : Term → Prop

def Tests.sound (d : Tests k) (n : Nat) :=
  (∀ f x j, Typable n (.app f x) → d.left j f → d.right j x → False) ∧
  (∀ t, Typable n t → d.later t → False)

/-- The final predicate can include arbitrary further sound tests,
subterm visits, exchanges or strong reductions. -/
def Tests.reject (d : Tests k) (r : Rows n h) (i : Fin h) :=
  ∃ s, Mix r s ∧
    ((∃ j, d.left j s.fn ∧ d.right j (pick n i)) ∨
      d.later s.fn ∨ d.later (pick n i) ∨
      ∃ p t, Beta (s.run i) p t ∧ d.later t)

def point (n : Nat) (i : Fin h) := storeBits n (fun j => decide (i = j))

theorem diagonal (n : Nat) (i j : Fin h) : (point n i).agree j ↔ i ≠ j := by
  rw [point,getBit,decide_eq_false_iff_not]

theorem freshColumn (many : 2 ≤ h) (i : Fin h) : ∃ j : Fin h, i ≠ j := by
  by_cases z : i.val = 0
  · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; simp [z] at this⟩
  · exact ⟨⟨0,by omega⟩,fun e => z (congrArg Fin.val e)⟩

/-- On a singleton disagreement every witness must isolate that
selector. The proof does not assume that a particular mix is tried. -/
theorem isolate (pos : 2 ≤ n) (many : 2 ≤ h) (d : Tests k) (ok : d.sound n)
    (i : Fin h) (bad : d.reject (point n i) i) :
    ∃ a, d.right a (pick n i) ∧ ∀ j : Fin h, d.right a (pick n j) → i = j := by
  obtain ⟨s,mix,b⟩ := bad
  have good : ∀ j, i ≠ j → Typable n (s.run j) :=
    fun j ne => (s.lookup pos j).mpr (mix j ((diagonal n i j).mpr ne))
  rcases b with ⟨a,l,r⟩ | l | r | ⟨_,t,e,z⟩
  · refine ⟨a,r,fun j u => Classical.byContradiction fun ne => ?_⟩
    exact ok.1 _ _ a (good j ne) l u
  · obtain ⟨j,ne⟩ := freshColumn many i
    exact (ok.2 _ (good j ne).function l).elim
  · obtain ⟨j,ne⟩ := freshColumn many i
    have g := ((point n j).lookup pos i).mpr ((diagonal n j i).mpr ne.symm)
    exact (ok.2 _ g.argument r).elim
  · exact (ok.2 t (monotone (Nat.zero_le _) (s.goodStep i e)) z).elim

theorem needPairs (pos : 2 ≤ n) (many : 2 ≤ h) (d : Tests k) (ok : d.sound n)
    (covers : ∀ i : Fin h, d.reject (point n i) i) : h ≤ k := by
  have g := fun i => isolate pos many d ok i (covers i)
  let f := fun i => Classical.choose (g i)
  have spec : ∀ i, d.right (f i) (pick n i) ∧ ∀ j : Fin h, d.right (f i) (pick n j) → i = j :=
    fun i => Classical.choose_spec (g i)
  have inj : ∀ ⦃i j⦄, f i = f j → i = j := by
    intro i j e
    exact (spec i).2 j (by rw [e]; exact (spec j).1)
  have unique : ((List.finRange h).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange h).imp (fun ne e => ne (inj e)))
  have count := unique.length_le_of_subset (l₂ := List.finRange k) (fun x _ => List.mem_finRange x)
  simpa using count

theorem missed (pos : 2 ≤ n) (d : Tests k) (ok : d.sound n) :
    ∃ i : Fin (k+2), Scoped 0 ((point n i).run i) ∧
      ¬ Typable n ((point n i).run i) ∧ ¬ d.reject (point n i) i := by
  apply Classical.byContradiction
  intro no
  have cover : ∀ i : Fin (k+2), d.reject (point n i) i := by
    intro i
    apply Classical.byContradiction
    intro miss
    exact no ⟨i,Rows.closed _ _,fun h => ((diagonal _ _ _).mp
      (((point n i).lookup pos i).mp h)) rfl,miss⟩
  have z := needPairs pos (by omega) d ok cover
  omega

end FrontierResearch.Column
