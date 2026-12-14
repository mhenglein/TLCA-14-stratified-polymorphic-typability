import FrontierResearch.DifferenceGraph

namespace FrontierResearch.Difference

/-- Traverse the calls in either direction. Forward traversal contributes
one unit, backward traversal subtracts one. Vertices are binders. -/
inductive Walk (g : Graph) : Nat → Nat → Int → Prop where
  | stay : Walk g i i 0
  | call : (i,j) ∈ g → Walk g i j 1
  | rev : Walk g i j d → Walk g j i (-d)
  | join : Walk g i j d → Walk g j k e → Walk g i k (d+e)

def Quiet (g : Graph) := ∀ i d, Walk g i i d → d = 0

theorem Balanced.quiet (b : Balanced g) : Quiet g := by
  obtain ⟨h,e⟩ := b
  have count {i j : Nat} {d : Int} (w : Walk g i j d) : (h i : Int) = h j + d := by
    induction w with
    | stay => simp
    | @call i j p => have z : h i = h j + 1 := e _ p; omega
    | rev _ ih => omega
    | join _ _ ih jh => omega
  intro i d w
  have := count w
  omega

/-- A common origin for each connected component, isolated points included. -/
noncomputable def origin (g : Graph) (i : Nat) :=
  Classical.choose (show ∃ j d, Walk g i j d from ⟨_,_,.stay⟩)

theorem path (g : Graph) (i : Nat) : ∃ d, Walk g i (origin g i) d :=
  Classical.choose_spec (show ∃ j d, Walk g i j d from ⟨_,_,.stay⟩)

theorem originEq (e : (i,j) ∈ g) : origin g i = origin g j := by
  have h : (fun k => ∃ d, Walk g i k d) = (fun k => ∃ d, Walk g j k d) := by
    funext k
    apply propext
    exact ⟨fun ⟨_,w⟩ => ⟨_,.join (.rev (.call e)) w⟩,
      fun ⟨_,w⟩ => ⟨_,.join (.call e) w⟩⟩
  unfold origin
  exact (show ∀ (p q : Nat → Prop) (hp : ∃ i, p i) (hq : ∃ j, q j),
      p = q → Classical.choose hp = Classical.choose hq from
    fun _ _ _ _ z => by cases z; rfl) _ _ _ _ h

theorem liftFinite (g : Graph) (h : Nat → Int) :
    ∃ z : Int, ∀ e ∈ g, 0 ≤ h e.1 + z ∧ 0 ≤ h e.2 + z := by
  induction g with
  | nil => exact ⟨0,by simp⟩
  | cons a es ih =>
    obtain ⟨z,p⟩ := ih
    refine ⟨max z (max (-h a.1) (-h a.2)),?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | r
    · omega
    · have := p e r; omega

theorem Quiet.balanced (q : Quiet g) : Balanced g := by
  let h (i : Nat) := Classical.choose (path g i)
  have w (i : Nat) : Walk g i (origin g i) (h i) := Classical.choose_spec (path g i)
  obtain ⟨z,r⟩ := liftFinite g h
  refine ⟨fun i => (h i + z).toNat,?_⟩
  rintro ⟨i,j⟩ p
  have t := w i
  rw [originEq p] at t
  have eq := q i _ ((Walk.call p).join ((w j).join t.rev))
  have le : 0 ≤ h i + z ∧ 0 ≤ h j + z := r _ p
  change (h i + z).toNat = (h j + z).toNat + 1
  omega

/-- The operational criterion uses just signed traversals on the
original incidence relation, with no witness labels. -/
theorem criterion (pos : 1 ≤ n) (p : Fits m g) :
    Typable n (program m k g) ↔ k+2 ≤ n ∨ Quiet g := by
  rw [exact pos p]
  exact or_congr Iff.rfl ⟨Balanced.quiet,Quiet.balanced⟩

end FrontierResearch.Difference
