import FrontierResearch.WidthSame

namespace FrontierResearch.Width
open Term Blot Redirect Prefix

theorem renBlock (i d : Nat) (ρ : Nat → Nat) :
    (add ident (.var i) d).ren ρ = add ident (.var (ρ i)) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [add,ren,ih,add]; rfl

theorem take (a : Source j 1 i ρ u v) (h : Thin (i+1) t u) (w : Uniform b i t) (l : j < b)
    (e : ρ i = 0) (g : ∀ d, i+1 ≤ d → 1 ≤ ρ d) :
    Thin 1 (add ident (.var 0) (j+1)) v := by
  induction a generalizing t with
  | here p =>
    have z := h.up g
    rwa [(original (line p) h w l).2,renBlock,e] at z
  | fn _ ih => cases h with | app f _ => exact ih f w.2.1 e g
  | arg _ ih => cases h with | app _ x => exact ih x w.2.2 e g
  | body _ ih =>
    cases h with
    | lam p =>
      apply ih p w e
      intro d m
      cases d with
      | zero => omega
      | succ d => exact g d (by omega)

theorem replace (p : Line i (j+1+k) u) (h : Thin (i+1) t u) (w : Uniform b i t)
    (l : j < b) (v' : Thin (i+1) (add ident (.var i) (j+1)) v) (g : i+1 ≤ y) :
    Thin (i+1) t (fill y v k) := by
  induction k generalizing t u with
  | zero =>
    rw [(original p h w l).2]
    exact v'
  | succ k ih =>
    cases p with
    | more a =>
      cases h with
      | app f _ => exact .app (ih a f w.2.1) (.hole g)

theorem put (a : Target j k i y v u r) (h : Thin (i+1) t u) (w : Uniform b i t) (l : j < b)
    (v' : Thin (i+1) (add ident (.var i) (j+1)) v) (g : i+1 ≤ y) :
    Thin (i+1) t r := by
  induction a generalizing t with
  | here p =>
    have q := line p
    rw [show j+k+1 = j+1+k by omega] at q
    exact replace q h w l v' g
  | fn _ ih => cases h with | app f x => exact .app (ih f w.2.1 v' g) x
  | arg _ ih => cases h with | app f x => exact .app f (ih x w.2.2 v' g)
  | body _ ih =>
    cases h with
    | lam q =>
      have p := v'.up (ρ := Nat.succ) (fun _ m => Nat.succ_le_succ m)
      rw [renBlock] at p
      exact .lam (ih q w p (Nat.succ_le_succ g))

theorem site (h : Move n j y t u) : ∃ p v, Beta t p v := by
  induction h with
  | root => exact ⟨_,_,.root⟩
  | fn _ ih => obtain ⟨_,_,e⟩ := ih; exact ⟨_,_,.fn e⟩
  | arg _ ih => obtain ⟨_,_,e⟩ := ih; exact ⟨_,_,.arg e⟩
  | body _ ih => obtain ⟨_,_,e⟩ := ih; exact ⟨_,_,.body e⟩

/-- Even when the positions overlap, both were read in the same
erasure. A short transfer gives another erasure of the original. -/
theorem stable (f : Final (.lam t)) (a : Final x) (q : Uniform b 0 t)
    (h : Thin 0 (.app (.lam t) x) s) (l : j < b) (m : Prefix.Step n j s u) :
    Thin 0 (.app (.lam t) x) u := by
  have e : Thin 0 (.app (.lam t) x) s.shift := h.rename (by simp) (by simp)
  unfold Prefix.Step at m
  generalize s.shift = z at e m
  cases m with
  | root _ _ r p =>
    cases e with
    | app v w =>
      cases v with
      | lam d => exact .app (.lam (put p d q l (take r d q l rfl (fun _ g => g)) (Nat.le_refl 1))) w
  | fn r =>
    cases e with
    | app v _ => obtain ⟨_,_,p⟩ := site r; exact (normal f v p).elim
  | arg r =>
    cases e with
    | app _ w => obtain ⟨_,_,p⟩ := site r; exact (normal a w p).elim
  | body => cases e

end FrontierResearch.Width
