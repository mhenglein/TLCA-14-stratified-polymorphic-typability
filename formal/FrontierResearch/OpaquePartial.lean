import FrontierResearch.OpaqueWitness

namespace FrontierResearch.Opaque
open Term Ty Hide

/-- Replace a nonempty selection of occurrences of i by v.
The caller passes v already shifted over the retained parameter. -/
inductive SomeUses : Nat → Term → Term → Term → Prop where
  | hit : SomeUses i v (.var i) v
  | fn : SomeUses i v f g → SomeUses i v (.app f t) (.app g t)
  | arg : SomeUses i v t u → SomeUses i v (.app f t) (.app f u)
  | both : SomeUses i v f g → SomeUses i v t u → SomeUses i v (.app f t) (.app g u)
  | under : SomeUses (i+1) v.shift b d → SomeUses i v (.lam b) (.lam d)

def partialRoot : Term → Term → Prop
  | .app (.lam b) u, .app (.lam d) v => v = u ∧ SomeUses 0 u.shift b d
  | _, _ => False

def big (k : Nat) := Ty.arr (inner k) (pad k (inner k))

theorem innerClosed (k : Nat) : Closed (inner k) :=
  (small (Γ := []) (n := 0) k).closed (by simp [Clean])

theorem bigClosed (k : Nat) : Closed (big k) :=
  (large (Γ := []) (n := 0) k).closed (by simp [Clean])

/-- Keeping a single variable occurrence determines which of the two
projection types it needs. With no occurrence either type works. -/
theorem atPair (s : SomeUses i (first k) (.app (.var i) (.var i)) d) :
    ∃ a, (a = inner k ∨ a = big k) ∧ ∀ Γ : List Ty, Γ[i]? = some a →
      Deriv 0 Γ d (pad k (inner k)) := by
  cases s with
  | fn f =>
    cases f
    exact ⟨_,.inl rfl,fun _ e => .app (large k) (.var e)⟩
  | arg v =>
    cases v
    exact ⟨_,.inr rfl,fun _ e => .app (.var e) (small k)⟩
  | both f v =>
    cases f
    cases v
    exact ⟨_,.inl rfl,fun _ _ => .app (large k) (small k)⟩

theorem underPair (s : SomeUses i (first k) (twice i j) d) :
    ∃ a, (a = inner k ∨ a = big k) ∧ ∀ Γ : List Ty, Γ[i]? = some a →
      Deriv 0 Γ d (pad j (pad k (inner k))) := by
  induction j generalizing i d with
  | zero => exact atPair s
  | succ j ih =>
    unfold twice at s
    cases s with
    | under r =>
      rw [shift,firstRen] at r
      obtain ⟨a,c,h⟩ := ih r
      exact ⟨a,c,fun Γ e => .lam (a := polyId) ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
        (h (_ :: Γ) e)⟩

theorem selective (s : partialRoot (witness k) u) : Typable 0 u := by
  match u with
  | .app (.lam d) v =>
    change v = first k ∧ SomeUses 0 (first k).shift (twice 0 k) d at s
    obtain ⟨rfl,r⟩ := s
    rw [shift,firstRen] at r
    obtain ⟨a,c,h⟩ := underPair r
    have g : Deriv 0 [] (first k) a := by
      rcases c with rfl | rfl
      · exact small _
      · exact large _
    exact ⟨[],_,by simp [Clean],.app (.lam (g.closed (by simp [Clean])) (h [a] rfl)) g⟩
  | .app (.app _ _) _ | .app (.var _) _ | .var _ | .lam _ => exact False.elim s

end FrontierResearch.Opaque
