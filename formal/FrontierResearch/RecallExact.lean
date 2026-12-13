import FrontierResearch.RecallPath
import FrontierResearch.TransferBoundArity

namespace FrontierResearch.Recall
open Term Ty Grow Relay Switch Hide

theorem Back.ren (h : Back i t l a) (ρ : Nat → Nat) :
    Back (ρ i) (t.ren ρ) l a := by
  induction h generalizing ρ with
  | var => exact .var
  | lam _ ih => exact .lam (ih (liftIndex ρ))
  | app _ ih => exact .app (ih ρ)

theorem Back.ignore (h : Back i t l a) (k : Nat) :
    Back i (Used.ignore k t) (l+k) a := by
  induction k with
  | zero => exact h
  | succ k ih => exact .lam (ih.ren Nat.succ)

theorem Back.trailI (h : Back i t l a) (k : Nat) :
    Back i (trail k t) l (a+k) := by
  induction k generalizing t a with
  | zero => exact h
  | succ k ih =>
    rw [trail,show a+(k+1) = a+1+k by omega]
    exact ih (.app h)

def body (d : Nat) := Term.app (.var 0) (trail d (.var 0))

def test (k d : Nat) := Term.app (.lam (body d)) (first k)

/-- Even d=0 is a genuine return to the same binder. A declaration
using only arity of the final reduct would forget the returned p. -/
theorem visit (k d : Nat) : Visit 0 k d 0 (first k).shift (body d) := by
  rw [shift,firstRen]
  have h := (Back.var (i := 0)).trailI d
  rw [Nat.zero_add] at h
  have b := h.ignore k
  rw [Nat.zero_add] at b
  exact .here .one (returns k _) b

theorem fail (a : n ≤ k+1) (s : d < k+1) : Alarm n (body d) (first k) :=
  ⟨0,k,d,.start (.refl _) (by rw [Redirect.arityFirst];omega),visit k d,by omega⟩

theorem long (pos : 2 ≤ n) (h : k+1 ≤ d) : Typable n (test k d) := by
  have cp : Closed polyId := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  have p : Deriv n [] (first k) (.arr polyId (pad k polyId)) := padFirst k cp
  have u : Deriv n [.arr polyId (pad k polyId)] (.var 0) (.arr polyId (pad k polyId)) :=
    .var rfl
  have b : Deriv n [.arr polyId (pad k polyId)] (trail d (.var 0)) polyId := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [TransferBound.trailPlus,trail]
    exact TransferBound.repeatI pos j (Used.along k (.app u (weakenClosed (identityType _))))
  exact ⟨[],_,by simp [Clean],.app (.lam (p.closed (by simp [Clean])) (.app u b)) p⟩

theorem higher (le : k+2 ≤ n) (d : Nat) : Typable n (test k d) := by
  have u : Deriv n [selector k] (.var 0) (selector k) := .var rfl
  have q : Clean (.scope 0) [selector k] := by simp [Clean,selectorClosed]
  have arg : ∃ a, Deriv n [selector k] (trail d (.var 0)) a := by
    cases d with
    | zero => exact ⟨_,u⟩
    | succ d =>
      have cp : Closed polyId := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
      have h := Deriv.app (startCall u le cp) (weakenClosed (identityType _))
      by_cases m : k ≤ d
      · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le m
        rw [trail,TransferBound.trailPlus]
        exact ⟨_,TransferBound.repeatI (by omega) e (trailType (by omega) k cp h)⟩
      · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge m))
        rw [← addWait] at h
        exact ⟨_,trailType (by omega) d (waitClosed e cp) h⟩
  obtain ⟨_,v⟩ := arg
  exact ⟨[],_,by simp [Clean],.app (.lam (selectorClosed _)
    (.app (startCall u le (v.closed q)) v)) (projectionType _ _)⟩

theorem exact (pos : 2 ≤ n) (k d : Nat) :
    Typable n (test k d) ↔ k+2 ≤ n ∨ k+1 ≤ d := by
  refine ⟨fun h => ?_,fun h => h.elim (fun le => higher le d) (long pos)⟩
  by_cases e : k+2 ≤ n
  · exact .inl e
  exact .inr (Nat.le_of_not_gt (fun l => reject (fail (n := n) (by omega) l) h))

theorem complete (pos : 2 ≤ n) (k d : Nat) :
    Alarm n (body d) (first k) ↔ ¬ Typable n (test k d) := by
  refine ⟨reject,fun h => ?_⟩
  rw [exact pos] at h
  exact fail (by omega) (by omega)

end FrontierResearch.Recall
