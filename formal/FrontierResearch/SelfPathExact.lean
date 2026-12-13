import FrontierResearch.SelfPathShort

namespace FrontierResearch.SelfPath
open Term Blot Width Hide

theorem leave (pos : 2 ≤ n) (f : Final t) (a : Typable n (.app t t))
    (h : Thin 0 (.app dup t) s) (e : Exit s u) : Typable n u := by
  cases e with
  | left =>
    cases h with
    | app l _ => exact thin (by omega) (monotone (by omega) strictOne.1) l
  | right =>
    cases h with
    | app _ r => exact thin (by omega) a.argument r
  | step p =>
    obtain ⟨_,m,z⟩ := liftBeta h p
    obtain ⟨_,rfl⟩ := (duplicateRoot f).2 m
    exact thin (by omega) a z
  | body => cases h
  | spread p =>
    apply (p.keep pos .hole).mp
    cases p with
    | root =>
      cases h with
      | app l r =>
        have d := (dupDiscard n _).mpr ⟨pos,discardBody (by omega) (thin (by omega) a.argument r)⟩
        exact thin (by omega) d (.app l (.refl _))
    | fn q => cases h with
      | app l _ => obtain ⟨_,_,v⟩ := q.site; exact (normal .dup l v).elim
    | arg q => cases h with
      | app _ r => obtain ⟨_,_,v⟩ := q.site; exact (normal f r v).elim
    | body => cases h

theorem invariant (pos : 2 ≤ n) (f : Final t) (a : Typable n (.app t t))
    (h : Path n b (.app dup t) u) : Thin 0 (.app dup t) u ∨ Typable n u := by
  induction h with
  | start => exact .inl (.refl _)
  | erase _ e ih => exact ih.imp (fun p => p.trans e) (fun p => thin (by omega) p e)
  | swap _ e ih =>
    exact .inr ((ih.resolve_left (fun d => swap f d e)).swap e)
  | redirect _ e ih =>
    exact .inr (Redirect.redirect e (by omega) (ih.resolve_left
      (fun d => redirect pos f (d.rename (ρ := Nat.succ) (by simp) (by simp)) e)))
  | copy _ _ e ih =>
    exact .inr (Prefix.preserve (by omega) e (ih.resolve_left
      (fun d => transfer pos f (d.rename (ρ := Nat.succ) (by simp) (by simp)) e)))
  | exit _ e ih => exact .inr (ih.elim (fun d => leave pos f a d e) (e.keep pos))

/-- Every finite sequence of copy moves has a maximum width.
The equivalence holds for each bound separately. -/
theorem exitIff (pos : 2 ≤ n) (f : Final t) (b : Nat) :
    (∃ s u, Path n b (.app dup t) s ∧ Exit s u ∧ ¬ Typable n u) ↔
      ¬ Typable n (.app t t) := by
  constructor
  · rintro ⟨_,_,h,e,no⟩ a
    exact no ((invariant pos f a h).elim (fun d => leave pos f a d e) (e.keep pos))
  · exact fun no => ⟨_,_,.start,.step .root,no⟩

theorem blocked (pos : 2 ≤ n) (f : Final t) (a : Typable n (.app t t)) :
    ¬ Path n b (.app dup t) (.app dup dup) :=
  fun h => (exitIff pos f b).mp ⟨_,_,h,.step .root,noLoop _⟩ a

theorem projected (k n : Nat) : Typable n (.app (first k) (first k)) :=
  ⟨[],_,by simp [Clean],.app (padFirst k (selectorClosed k)) (projectionType k n)⟩

/-- Increasing the bound cannot turn loop reachability into a
complete rejection test, even on closed one-redex terms. -/
theorem gap (pos : 2 ≤ n) :
    ¬ Typable n (.app dup (first (n-1))) ∧
    (∀ b, ¬ Path n b (.app dup (first (n-1))) (.app dup dup)) ∧
    ∀ b s u, Path n b (.app dup (first (n-1))) s → Exit s u → Typable n u := by
  refine ⟨fun h => ?_,fun _ => blocked pos (Silent.firstFinal _) (projected _ _),?_⟩
  · have := (projectionOrder _ _).mp h
    omega
  · intro b s u h e
    exact (invariant pos (Silent.firstFinal _) (projected _ _) h).elim
      (fun d => leave pos (Silent.firstFinal _) (projected _ _) d e) (e.keep pos)

/-- The failure criterion is inhabited even at zero copying width. -/
theorem active (n b : Nat) :
    ∃ s u, Path n b (.app dup dup) s ∧ Exit s u ∧ ¬ Typable n u :=
  ⟨_,_,.start,.step .root,noLoop _⟩

end FrontierResearch.SelfPath
