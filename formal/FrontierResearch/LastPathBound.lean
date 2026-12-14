import FrontierResearch.LastPathTyping

namespace FrontierResearch.LastPath
open Term Blot Used Hide Width

theorem lambdas (h : Thin i t u) : arity u ≤ arity t := by
  induction h with
  | var | app | hole => exact Nat.zero_le _
  | lam _ ih => exact Nat.succ_le_succ ih

/-- Beyond the identical inputs, both inequalities are tight.
Any surviving wide transfer loses the final identity. -/
theorem wide (hi : k+2 ≤ n) (l : j+1 ≤ i) (h : Thin 0 (program j k t) s)
    (p : Prefix.Step n i s u) : Typable n u := by
  obtain ⟨_,f,g⟩ := operands j k t
  have e : Thin 0 (program j k t) s.shift := h.rename (by simp) (by simp)
  unfold Prefix.Step at p
  generalize s.shift = z at e p
  cases p with
  | @root d _ _ _ _ _ le ar a r =>
    cases e with
    | app v w =>
      have m := Nat.le_trans ar (lambdas w)
      rw [supplier,arity,(gatherForm j k (d := 1) (z := .var 0) .var Nat.zero_lt_one).2.2] at m
      have iq : i = j+1 := by omega
      subst i
      have dq : d = k+1 := by omega
      subst d
      cases v with
      | lam b => exact paid (by omega) b a r w
  | fn r =>
    cases e with
    | app v _ => obtain ⟨_,_,p⟩ := Width.site r; exact (normal f.lam v p).elim
  | arg r =>
    cases e with
    | app _ w => obtain ⟨_,_,p⟩ := Width.site r; exact (normal g w p).elim
  | body => cases e

theorem invariant (hi : k+2 ≤ n) (h : Path n b (program j k t) u) :
    Thin 0 (program j k t) u ∨ Typable n u := by
  have pos : 2 ≤ n := by omega
  obtain ⟨_,f,g⟩ := operands j k t
  have w := Width.inputs j k t
  have q := same w
  induction h with
  | start => exact .inl (.refl _)
  | erase _ e ih => exact ih.imp (fun a => a.trans e) (fun a => thin (by omega) a e)
  | swap _ e ih => exact ih.imp (fun a => swapClosed f.lam g q a e) (fun a => a.swap e)
  | redirect _ e ih =>
    exact ih.imp (fun a => changeClosed f.lam g q Nat.zero_lt_one
      (a.rename (ρ := Nat.succ) (by simp) (by simp)) e) (Redirect.redirect e (by omega))
  | @copy _ i _ _ _ e ih =>
    rcases ih with a | a
    · by_cases l : i < j+1
      · exact .inl (stable f.lam g w a l e)
      exact .inr (wide hi (by omega) a e)
    exact .inr (Prefix.preserve (by omega) e a)
  | exit _ e ih => exact .inr (ih.elim (fun a => leave pos a e) (e.keep pos))

theorem safeExit (hi : k+2 ≤ n) (h : Path n b (program j k t) s) (e : Exit s u) :
    Typable n u :=
  (invariant hi h).elim (fun a => leave (by omega) a e) (e.keep (by omega))

theorem collapse {alarm : Term → Prop} (hi : k+2 ≤ n) (ok : ∀ u, Typable n u → ¬ alarm u) :
    (∃ u, Path n b (program j k t) u ∧ alarm u) ↔
      ∃ u, Thin 0 (program j k t) u ∧ alarm u := by
  constructor
  · rintro ⟨u,p,a⟩
    exact ⟨u,(invariant hi p).resolve_right (fun d => ok _ d a),a⟩
  · rintro ⟨_,h,a⟩
    exact ⟨_,.erase .start h,a⟩

end FrontierResearch.LastPath
