import FrontierResearch.LastSlotExact

namespace FrontierResearch.TransferBound
open Term Prefix Blot

/-- The raw operation, without any guard. The supply has exactly m
leading lambdas. There are j+1 copied arguments and k erased ones. -/
inductive Change (j k m : Nat) : Nat → Term → Term → Prop where
  | root : arity s = m →
      Source j (y+1) 0 id t v → Target j k 0 (y+1) v t u →
      Change j k m y (.app (.lam t) s) (.app (.lam u) s)
  | fn : Change j k m y t r → Change j k m y (.app t a) (.app r a)
  | arg : Change j k m y t r → Change j k m y (.app a t) (.app a r)
  | body : Change j k m (y+1) t r → Change j k m y (.lam t) (.lam r)

def Safe (n j k m : Nat) :=
  ∀ {t u}, Change j k m 0 t.shift u → Typable n t → Typable n u

theorem shortenCall (p : Redirect.Call i (j+k) t) (a : l ≤ k) (v : Term) (y : Nat) :
    ∃ w, Target j l i y v t w ∧ Thin y w (fill y v k) := by
  induction k generalizing t with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero a
    exact ⟨_,.here p,.refl _⟩
  | succ k ih =>
    by_cases e : l = k+1
    · subst l; exact ⟨_,.here p,.refl _⟩
    cases p with
    | more c =>
      obtain ⟨_,s,h⟩ := ih c (by omega)
      exact ⟨_,.fn s,.app h (.hole (Nat.le_refl _))⟩

theorem shorten (p : Target j k i y v t u) (a : l ≤ k) :
    ∃ w, Target j l i y v t w ∧ Thin y w u := by
  induction p with
  | here c => exact shortenCall c a _ _
  | fn _ ih =>
    obtain ⟨_,s,h⟩ := ih
    exact ⟨_,.fn s,.app h (.refl _)⟩
  | arg _ ih =>
    obtain ⟨_,s,h⟩ := ih
    exact ⟨_,.arg s,.app (.refl _) h⟩
  | body _ ih =>
    obtain ⟨_,s,h⟩ := ih
    exact ⟨_,.body s,.lam h⟩

/-- One minimal transfer followed by an erasure, never another
transfer. Extra erased positions need not be backed by lambdas. -/
theorem factor (pos : 2 ≤ n) (a : n ≤ k+2) (b : j+n ≤ m) (p : Change j k m y t u) :
    ∃ w, MoveWith 1 n j y t w ∧ Thin y w u := by
  induction p with
  | root ar s r =>
    obtain ⟨_,q,h⟩ := shorten r (l := n-2) (by omega)
    exact ⟨_,.root (by omega) (by omega) s q,.app (.lam h) (.refl _)⟩
  | fn _ ih =>
    obtain ⟨_,s,h⟩ := ih
    exact ⟨_,.fn s,.app h (.refl _)⟩
  | arg _ ih =>
    obtain ⟨_,s,h⟩ := ih
    exact ⟨_,.arg s,.app (.refl _) h⟩
  | body _ ih =>
    obtain ⟨_,s,h⟩ := ih
    exact ⟨_,.body s,.lam h⟩

theorem enough (pos : 2 ≤ n) (a : n ≤ k+2) (b : j+n ≤ m) : Safe n j k m := by
  intro t u p d
  obtain ⟨_,s,h⟩ := factor pos a b p
  exact thin (by omega) (LastSlot.preserve (by omega) s d) h

end FrontierResearch.TransferBound
