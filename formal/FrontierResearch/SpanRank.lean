import FrontierResearch.SpanWalk

namespace FrontierResearch.Span

variable {g : Graph m}

/-- Pick one origin in each connected component. -/
noncomputable def root (g : Graph m) (i : Fin m) :=
  Classical.choose (show ∃ j d, Walk g i j d from ⟨_,_,.stay⟩)

theorem path (g : Graph m) (i : Fin m) : ∃ d, Walk g i (root g i) d :=
  Classical.choose_spec (show ∃ j d, Walk g i j d from ⟨_,_,.stay⟩)

theorem sameRoot (w : Walk g i j d) : root g i = root g j := by
  have eq : (fun a => ∃ z, Walk g i a z) = (fun a => ∃ z, Walk g j a z) := by
    funext a
    apply propext
    exact ⟨fun ⟨_,v⟩ => ⟨_,w.rev.join v⟩,fun ⟨_,v⟩ => ⟨_,w.join v⟩⟩
  unfold root
  exact (show ∀ (p q : Fin m → Prop) (hp : ∃ i, p i) (hq : ∃ j, q j),
      p = q → Classical.choose hp = Classical.choose hq from
    fun _ _ _ _ z => by cases z; rfl) _ _ _ _ eq

theorem bounds (a : Fin m → Int) : ∃ b : Nat, ∀ i, -(b : Int) ≤ a i ∧ a i ≤ b := by
  suffices ∀ is : List (Fin m), ∃ b : Nat, ∀ i ∈ is, -(b : Int) ≤ a i ∧ a i ≤ b by
    obtain ⟨b,p⟩ := this (List.finRange m)
    exact ⟨b,fun i => p i (List.mem_finRange i)⟩
  intro is
  induction is with
  | nil => exact ⟨0,by simp⟩
  | cons i is ih =>
    obtain ⟨b,p⟩ := ih
    refine ⟨b+(a i).natAbs,?_⟩
    intro j h
    rcases List.mem_cons.mp h with rfl | e
    · omega
    · have := p j e; omega

/-- Keep distinct components sufficiently far apart. Thus an accidental
equality at any of the finitely many tested offsets is impossible. -/
theorem lengths (q : Quiet g) (k limit : Nat) :
    ∃ h : Fin m → Nat, (∀ i, k+1 ≤ h i) ∧ (∀ i j d, g i j d → h i = h j + d) ∧
      ∀ i j d, d ≤ limit → h i = h j + d → Walk g i j d := by
  let a (i : Fin m) := Classical.choose (path g i)
  have w (i) : Walk g i (root g i) (a i) := Classical.choose_spec (path g i)
  obtain ⟨b,p⟩ := bounds a
  let gap := 2*b + limit + 1
  let base (i : Fin m) := (root g i).val * gap
  let h (i : Fin m) := (a i + b).toNat + (k+1) + base i
  refine ⟨h,fun i => by unfold h; omega,?_,?_⟩
  · intro i j d e
    have r := sameRoot (Walk.edge e)
    have t := w i
    rw [r] at t
    have eq := q i _ ((Walk.edge e).join ((w j).join t.rev))
    have := p i
    have := p j
    unfold h base
    rw [r]
    omega
  · intro i j d l e
    have pi := p i
    have pj := p j
    unfold h at e
    have cmp (x y) (lt : (root g x).val < (root g y).val) : base x + gap ≤ base y := by
      simpa only [base,Nat.succ_mul] using Nat.mul_le_mul_right gap lt
    have r : root g i = root g j := by
      apply Fin.ext
      rcases Nat.lt_trichotomy (root g i).val (root g j).val with u | u | u
      · have := cmp i j u; unfold gap at this; omega
      · exact u
      · have := cmp j i u; unfold gap at this; omega
    have rb : base i = base j := by unfold base; rw [r]
    have t := w i
    rw [r] at t
    rw [show (d : Int) = a i + -a j by omega]
    exact t.join (w j).rev

end FrontierResearch.Span
