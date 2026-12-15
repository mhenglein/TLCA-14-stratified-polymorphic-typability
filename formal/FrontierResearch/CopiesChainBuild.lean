import FrontierResearch.CopiesChainTypes

namespace FrontierResearch.Copies
open Ty Term Overlay

noncomputable def atSlot (k : Nat) (w : Prop) : Ty := by
  classical
  exact if w then changeType k else poly

theorem slotType (k : Nat) (w : Prop) (Γ) : Deriv (k+1) Γ ident (atSlot k w) := by
  unfold atSlot
  split
  · exact identityChange k Γ
  · exact identPoly _ _

theorem slotClosed (k : Nat) (w : Prop) : Closed (atSlot k w) :=
  (slotType k w []).closed (by simp [Clean])

theorem useChange (e : Γ[i]? = some (atSlot k w)) (yes : w) :
    Deriv (k+1) Γ (.var i) (changeType k) := by
  exact .var (by simpa [atSlot,yes] using e)

theorem useSame (pos : 2 ≤ k+1) (e : Γ[i]? = some (atSlot k w)) (no : ¬ w)
    (c : Closed a) : Deriv (k+1) Γ (.var i) (.arr a a) :=
  openPoly (.var (by simpa [atSlot,no] using e)) pos c

/-- After a selected slot the predecessor can be used at both lengths. -/
def Enough (k : Nat) (S : Fin m → Prop) (v : Ty) (cs : List (Fin m)) :=
  v = shortType k ∨ v = longType k ∧ ∃ i ∈ cs, S i

theorem stepChain (pos : 2 ≤ k+1) (c : Clean (.scope 0) Γ)
    (f : Deriv (k+1) Γ (.var (i.val+d+1)) (.arr a b))
    (g : Deriv (k+1) Γ (.var 0) b) (u : Deriv (k+1) Γ (dummy k (m+d+1)) a)
    (t : Pass k (a::Γ) (chain k (d+1) cs)) :
    Pass k Γ (chain k d (m := m) (i :: cs)) := by
  obtain ⟨_,w⟩ := t
  have ca := u.closed c
  have r := keep (List.forall_mem_cons.mpr ⟨ca,c⟩) (g.shift c) w
  exact ⟨_,.app (share pos k c f (.lam ca r)) u⟩

theorem buildChain {S : Fin m → Prop} {cs : List (Fin m)}
    (pos : 2 ≤ k+1) (c : Clean (.scope 0) Γ) (h : Γ[m+d+1]? = some bottom)
    (env : ∀ i : Fin m, Γ[i.val+d+1]? = some (atSlot k (S i)))
    (e : Γ[0]? = some v) (s : Enough k S v cs) : Pass k Γ (chain k d cs) := by
  induction cs generalizing d Γ v with
  | nil =>
    simp [Enough] at s
    subst v
    have z : Deriv (k+1) Γ (.var 0) (shortType k) := .var e
    exact ⟨_,share pos k c (extendShort z) (.lam clBottom (shortAt (z.shift c) clBottom))⟩
  | cons i is ih =>
    have rest {a} (ca : Closed a) (l : Enough k S a is) :
        Pass k (a::Γ) (chain k (d+1) is) := by
      apply ih (v := a) (List.forall_mem_cons.mpr ⟨ca,c⟩) _ _ rfl l
      · rw [← Nat.add_assoc]; exact h
      · intro j; rw [← Nat.add_assoc]; exact env j
    by_cases yes : S i
    · refine stepChain pos c (useChange (env i) yes) ?_ (dummyShort k h)
        (rest (shortClosed k) (.inl rfl))
      rcases s with rfl | ⟨rfl,_⟩
      · exact extendShort (.var e)
      · exact .var e
    · rcases s with rfl | ⟨rfl,j,hj,u⟩
      · exact stepChain pos c (useSame pos (env i) yes (shortClosed k)) (.var e)
          (dummyShort k h) (rest (shortClosed k) (.inl rfl))
      · have tail : j ∈ is := (List.mem_cons.mp hj).resolve_left (by rintro rfl; exact yes u)
        exact stepChain pos c (useSame pos (env i) yes (longClosed k)) (.var e)
          (dummyLong k h) (rest (longClosed k) (.inr ⟨rfl,j,tail,u⟩))

end FrontierResearch.Copies
