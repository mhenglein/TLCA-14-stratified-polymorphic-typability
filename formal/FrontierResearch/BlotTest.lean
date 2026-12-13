import FrontierResearch.BlotRoute

namespace FrontierResearch.Blot
open Term Redirect

/-- Any choice of moves, including choices made from the entire
binding graph. At any application a binary predicate can reject.
After any contraction or descent, grant an arbitrary sound test. -/
inductive Detect (n : Nat) (alarm : Term → Term → Prop) (later : Term → Prop) : Term → Prop where
  | fire : alarm f x → Detect n alarm later (.app f x)
  | left : later f → Detect n alarm later (.app f x)
  | right : later x → Detect n alarm later (.app f x)
  | body : later t → Detect n alarm later (.lam t)
  | step : Beta t p u → later u → Detect n alarm later t
  | erase : Thin 0 t u → Detect n alarm later u → Detect n alarm later t
  | exchange : SwapStep n t u → Detect n alarm later u → Detect n alarm later t
  | redirect : Step n t u → Detect n alarm later u → Detect n alarm later t

structure Sound (n : Nat) (alarm : Term → Term → Prop) (later : Term → Prop) : Prop where
  root : ∀ f x, Typable n (.app f x) → ¬ alarm f x
  after : ∀ t, Typable n t → ¬ later t

theorem sound (pos : 1 ≤ n) (ok : Sound n alarm later) (d : Detect n alarm later t) :
    ¬ Typable n t := by
  intro p
  induction d with
  | fire a => exact ok.root _ _ p a
  | left a => exact ok.after _ p.function a
  | right a => exact ok.after _ p.argument a
  | body a => exact ok.after _ p.body a
  | step b a => exact ok.after _ (p.step b) a
  | erase h _ ih => exact ih (thin pos p h)
  | exchange h _ ih => exact ih (p.swap h)
  | redirect h _ ih => exact ih (Redirect.redirect h pos p)

theorem site (b : Change n i t u) : ∃ p w, Beta t p w := by
  induction b with
  | root => exact ⟨_,_,.root⟩
  | fn _ ih => obtain ⟨_,_,r⟩ := ih; exact ⟨_,_,.fn r⟩
  | arg _ ih => obtain ⟨_,_,r⟩ := ih; exact ⟨_,_,.arg r⟩
  | body _ ih => obtain ⟨_,_,r⟩ := ih; exact ⟨_,_,.body r⟩

theorem swapSite (b : SwapStep n t u) : ∃ p w, Beta t p w := by
  induction b with
  | root => exact ⟨_,_,.root⟩
  | fn _ ih => obtain ⟨_,_,r⟩ := ih; exact ⟨_,_,.fn r⟩
  | arg _ ih => obtain ⟨_,_,r⟩ := ih; exact ⟨_,_,.arg r⟩
  | body _ ih => obtain ⟨_,_,r⟩ := ih; exact ⟨_,_,.body r⟩

theorem normal (f : Final s) (a : Thin d s t) : Final t := by
  intro p u b
  obtain ⟨_,r,_⟩ := liftBeta a b
  exact f r

theorem swapClosed (f : Final (.lam t)) (g : Final x) (q : Same a 0 t)
    (h : Thin 0 (.app (.lam t) x) s) (b : SwapStep n s u) : Thin 0 (.app (.lam t) x) u := by
  cases b with
  | root _ p => cases h with
    | app l r => cases l with | lam d => exact .app (.lam (swapped p d q)) r
  | fn p =>
    cases h with
    | app l _ => obtain ⟨_,_,e⟩ := swapSite p; exact (normal f l e).elim
  | arg p =>
    cases h with
    | app _ r => obtain ⟨_,_,e⟩ := swapSite p; exact (normal g r e).elim
  | body => cases h

theorem changeClosed (f : Final (.lam t)) (g : Final x) (q : Same a 0 t) (c : Scoped 0 a)
    (h : Thin 0 (.app (.lam t) x) s) (b : Change n 0 s u) : Thin 0 (.app (.lam t) x) u := by
  cases b with
  | root _ _ take put => cases h with
    | app l r => cases l with | lam d => exact .app (.lam (repeatBody take put d q c)) r
  | fn p =>
    cases h with
    | app l _ => obtain ⟨_,_,e⟩ := site p; exact (normal f l e).elim
  | arg p =>
    cases h with
    | app _ r => obtain ⟨_,_,e⟩ := site p; exact (normal g r e).elim
  | body => cases h

/-- No history bound. A successful attempt on this class must fire a
root alarm on independently thinned versions of the original sides. -/
theorem isolate (pos : 1 ≤ n) (ok : Sound n alarm later)
    (f : Final (.lam t)) (g : Final x) (q : Same a 0 t) (c : Scoped 0 a)
    (pf : Typable n (.lam t)) (px : Typable n x)
    (pass : ∀ {p u}, Beta (.app (.lam t) x) p u → Typable n u)
    (h : Thin 0 (.app (.lam t) x) s) (d : Detect n alarm later s) :
    ∃ l r, Thin 0 (.lam t) l ∧ Thin 0 x r ∧ alarm l r := by
  induction d with
  | fire v => cases h with | app l r => exact ⟨_,_,l,r,v⟩
  | left v => cases h with | app l _ => exact (ok.after _ (thin pos pf l) v).elim
  | right v => cases h with | app _ r => exact (ok.after _ (thin pos px r) v).elim
  | body => cases h
  | step b v =>
    obtain ⟨_,e,z⟩ := liftBeta h b
    exact (ok.after _ (thin pos (pass e) z) v).elim
  | erase a _ ih => exact ih (h.trans a)
  | exchange a _ ih => exact ih (swapClosed f g q h a)
  | redirect a _ ih =>
    exact ih (changeClosed f g q c
      (h.rename (ρ := Nat.succ) (by simp) (by simp)) a)

theorem collapse (pos : 1 ≤ n) (ok : Sound n alarm later)
    (f : Final (.lam t)) (g : Final x) (q : Same a 0 t) (c : Scoped 0 a)
    (pf : Typable n (.lam t)) (px : Typable n x)
    (pass : ∀ {p u}, Beta (.app (.lam t) x) p u → Typable n u) :
    Detect n alarm later (.app (.lam t) x) ↔
      ∃ l r, Thin 0 (.lam t) l ∧ Thin 0 x r ∧ alarm l r :=
  ⟨isolate pos ok f g q c pf px pass (.refl _), by
    rintro ⟨_,_,l,r,w⟩
    exact .erase (.app l r) (.fire w)⟩

end FrontierResearch.Blot
