import FrontierResearch.SpanBlock

namespace FrontierResearch.Span
open Term Ty Shell

/-- Designate the lengths at which an input must be retained.
At other lengths an unused parameter accepts independent inputs. -/
def marked (h : Fin m → Nat) (r : Nat) := ∃ i, h i = r

open scoped Classical in
noncomputable def line (k : Nat) (h : Fin m → Nat) : Nat → Ty
  | 0 => bottom
  | j+1 => if marked h (j+1) then .arr (line k h (j-k)) (line k h j)
           else waitFor 1 (line k h j)
termination_by r => r

theorem clean (k : Nat) (h : Fin m → Nat) (r : Nat) : Closed (line k h r) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero => rw [line]; exact Nat.zero_lt_one
    | succ j =>
      rw [line]
      split
      · exact ⟨ih (j-k) (by omega),ih j (by omega)⟩
      · exact waitClosed _ (ih j (by omega))

theorem later (c : Clean (.scope 0) Γ) (d : Deriv n Γ t (line k h r)) :
    Deriv n Γ t.discard (line k h (r+1)) := by
  rw [line]
  split
  · exact .lam (clean _ _ _) (d.shift c)
  · exact d.discard c

theorem repeatLater (c : Clean (.scope 0) Γ) (d : Deriv n Γ t (line k h r)) (j : Nat) :
    Deriv n Γ (hold j t) (line k h (r+j)) := by
  induction j with
  | zero => exact d
  | succ _ ih => exact later c ih

/-- Every marked length r ≥ k+1 really is available to the
projection. The k skipped domains need not all look alike. -/
theorem supply (n k : Nat) (h : Fin m → Nat) (i) (p : k+1 ≤ h i) :
    Deriv n [] (first k) (line k h (h i)) := by
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le p
  have e : h i = r + k + 1 := by omega
  rw [e,line,if_pos (show marked h (r+k+1) from ⟨i,e⟩),Nat.add_sub_cancel]
  have c := clean k h r
  have v : Deriv n [line k h r] (.var 0) (line k h r) := .var rfl
  have q := repeatLater (by simp [Clean,c]) v k
  have w : delay 0 k = hold k (.var 0) := by
    have d := held 0 k Term.var
    have idSub := Term.undoRen (delay 0 k) (ρ := id) (σ := Term.var) fun _ => rfl
    rw [Term.renId] at idSub
    exact idSub.symm.trans d
  rw [first,w]
  exact .lam c q

theorem applyAt (pos : 2 ≤ n) (p : Deriv n Γ f (line k h (r+1)))
    (q : Deriv n Γ a (line k h j)) (v : marked h (r+1) → r+1 = j+(k+1)) :
    Deriv n Γ (.app f a) (line k h r) := by
  rw [line] at p
  split at p
  · rename_i w
    rw [show r-k = j by have := v w; omega] at p
    exact .app p q
  · exact .app (skipCall p pos (clean _ _ _) (clean _ _ _)) q

end FrontierResearch.Span
