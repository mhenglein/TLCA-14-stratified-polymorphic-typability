import FrontierResearch.WidthPath

namespace FrontierResearch.Width
open Term Hide Blot Used

theorem leave (pos : 2 ≤ n) (h : Thin 0 (program j k t) s) (e : Exit s u) :
    Typable n u := by
  obtain ⟨c,f,g⟩ := operands j k t
  cases e with
  | left =>
    cases h with
    | app l _ => exact thin (by omega) (monotone (by omega) (normalOne (normalAt f.lam c.1))) l
  | right =>
    cases h with
    | app _ r => exact thin (by omega) (monotone (by omega) (normalOne (normalAt g c.2))) r
  | body => cases h
  | step p =>
    obtain ⟨_,m,a⟩ := liftBeta h p
    exact thin (by omega) (monotone (by omega) (strict m)) a
  | spread p =>
    apply (p.keep pos .hole).mp
    cases p with
    | root =>
      cases h with
      | app l r => exact thin (by omega) (sever pos j k t) (.app l (lost r))
    | fn m =>
      cases h with
      | app l _ => obtain ⟨_,_,q⟩ := m.site; exact (normal f.lam l q).elim
    | arg m =>
      cases h with
      | app _ r => obtain ⟨_,_,q⟩ := m.site; exact (normal g r q).elim
    | body => cases h

/-- Once a path exits the erasures it can only visit typable terms. -/
theorem invariant (pos : 2 ≤ n) (h : Path n (j+1) (program j k t) u) :
    Thin 0 (program j k t) u ∨ Typable n u := by
  obtain ⟨_,f,g⟩ := operands j k t
  have w := inputs j k t
  have q := same w
  induction h with
  | start => exact .inl (.refl _)
  | erase _ e ih => exact ih.imp (fun a => a.trans e) (fun a => thin (by omega) a e)
  | swap _ e ih => exact ih.imp (fun a => swapClosed f.lam g q a e) (fun a => a.swap e)
  | redirect _ e ih =>
    exact ih.imp (fun a => changeClosed f.lam g q Nat.zero_lt_one
      (a.rename (ρ := Nat.succ) (by simp) (by simp)) e) (Redirect.redirect e (by omega))
  | copy _ l e ih =>
    exact ih.imp (fun a => stable f.lam g w a l e) (Prefix.preserve (by omega) e)
  | exit _ e ih => exact .inr (ih.elim (fun a => leave pos a e) (e.keep pos))

theorem safeExit (pos : 2 ≤ n) (h : Path n (j+1) (program j k t) s)
    (e : Exit s u) : Typable n u :=
  (invariant pos h).elim (fun a => leave pos a e) (e.keep pos)

/-- Every direct sound test on a reachable term can already be
applied to one erasure. It may read arbitrary binding information. -/
theorem collapse {alarm : Term → Prop} (pos : 2 ≤ n) (ok : ∀ u, Typable n u → ¬ alarm u) :
    (∃ u, Path n (j+1) (program j k t) u ∧ alarm u) ↔
      ∃ u, Thin 0 (program j k t) u ∧ alarm u := by
  constructor
  · rintro ⟨u,p,a⟩
    exact ⟨u,(invariant pos p).resolve_right (fun d => ok _ d a),a⟩
  · rintro ⟨_,h,a⟩
    exact ⟨_,.erase .start h,a⟩

theorem expose (le : n ≤ k+1) (j : Nat) (t : Term) :
    Path n (j+2) (program j k t) t := by
  obtain ⟨_,⟨_,r⟩,a⟩ := release j k t
  have p : Path n (j+2) (program j k t) (target j k t) :=
    .copy .start (Nat.lt_succ_self _) (transfer le j t)
  exact (p.steps r).inside a

/-- Strictness of the rejection test that reaches the literal loop.
The only variable resource is the number of inputs copied at once. -/
theorem hierarchy (pos : 2 ≤ n) (b : Nat) (hb : 1 ≤ b) :
    (∀ t, Path n b t (.app dup dup) → Path n (b+1) t (.app dup dup)) ∧
    ∃ t, ¬ Typable n t ∧ ¬ Path n b t (.app dup dup) ∧ Path n (b+1) t (.app dup dup) := by
  refine ⟨fun _ h => h.widen (Nat.le_succ _),?_⟩
  cases b with
  | zero => omega
  | succ j =>
    have p := expose (k := n-1) (n := n) (by omega) j (.app dup dup)
    exact ⟨_,fun a => noLoop n (p.keep pos a),
      fun h => noLoop n (safeExit pos h (.step .root)),p⟩

theorem two :
    ¬ Path 2 1 (program 0 1 (.app dup dup)) (.app dup dup) ∧
    Path 2 2 (program 0 1 (.app dup dup)) (.app dup dup) :=
  ⟨fun h => noLoop 2 (safeExit (by decide) h (.step .root)),expose (by decide) _ _⟩

end FrontierResearch.Width
