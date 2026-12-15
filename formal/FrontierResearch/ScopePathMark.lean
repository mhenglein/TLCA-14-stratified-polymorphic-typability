import FrontierResearch.ScopePathFresh

namespace FrontierResearch.ScopePath
open Ty Term Only Relay Switch Overlay Hide Crossing Shell

def diag (a : Ty) := Ty.arr a a

/-- The new variable v marks the input, preserving the result type. -/
def tag (s : Nat) := Term.lam (.app (first s) (.app (.var 1) (.var 0)))

theorem marked (lo : n ≤ s+1) (c : Ready n Γ) (v : Reduced n Γ (first s) a q) :
    Closed a.input ∧ Deriv n (diag a.input::Γ) (tag s) a := by
  obtain ⟨_,_,_,_,core,o,g,-⟩ := v.decompose
  cases core with
  | @lam b _ _ t _ cl m d =>
    cases o
    clear v
    have p : Deriv n Γ (first s) (.arr b t) := .lam cl d.forget
    induction g with
    | nil =>
      have h := (p.shift (b := diag b) c.clean).shift (b := b)
        (List.forall_mem_cons.mpr ⟨⟨cl,cl⟩,c.clean⟩)
      simp only [shift,firstRen] at h
      exact ⟨cl,.lam cl (.app h (.app (.var rfl) (.var rfl)))⟩
    | @step x a _ f cost g ih =>
      have y := Redirect.finish g p
      have l := (firstLocked (y.gen f) c.clean lo).2
      have z := l.2 (of_decide_eq_true cost).2
      rw [faceClose,levelClose (faceOk (y.closed c.clean))] at z
      have h := absent _ z
      change Closed (a.close x 0).input ∧ Deriv n (diag (a.close x 0).input::Γ) _ _
      rw [inputClose _ h]
      have fr := absent _ (freshInput (x := x) (d := 0) a)
      rw [inputClose _ h] at fr
      exact ⟨ih.1,.gen (List.forall_mem_cons.mpr ⟨⟨fr,fr⟩,f⟩) ih.2⟩

def Respects (b a : Ty) := ∀ x, b.ok (.fresh x) → a.ok (.fresh x)

theorem finishMark (g : Closes n (b::Γ) e r j) (f : Respects b a)
    (v : Deriv n (diag a::Γ) t e) : Deriv n (diag a::Γ) t r := by
  induction g with
  | nil => exact v
  | step h _ _ ih =>
    obtain ⟨z,u⟩ := List.forall_mem_cons.mp h
    exact .gen (List.forall_mem_cons.mpr ⟨⟨f _ z,f _ z⟩,u⟩) ih

/-- The marked application and the original body differ along just one path.
Siblings may mention arbitrary variables in the original scope. -/
inductive Mark (s : Nat) : Term → Term → Term → Prop where
  | proj : Mark s (first s) (.var 0) (tag s)
  | make : Mark s (maker s k) (.app (.var 0) (first s).shift)
      (.app (maker s k).shift (tag s))
  | fn : Mark s u b t → Mark s u (.app b (Term.shift v)) (.app t (Term.shift v))
  | arg : Mark s u b t → Mark s u (.app (Term.shift v) b) (.app (Term.shift v) t)

theorem mark (lo : n ≤ s+1) (c : Ready n Γ) (m : Mark s u b t)
    (p : Reduced n Γ u y q) (w : Reduced n (y::Γ) b r l) :
    ∃ a, Closed a ∧ Trim n a ∧ Respects y a ∧ Deriv n (diag a::Γ) t r := by
  induction m generalizing r l with
  | proj =>
    obtain ⟨_,_,_,_,core,o,g,-⟩ := w.decompose
    cases core with
    | var h =>
      cases h
      have f : Respects y y.input := fun _ => inputFresh
      have h := marked lo c p
      exact ⟨_,h.1,trimInput (p.trim c.trim),f,finishMark g f (Redirect.replay o h.2)⟩
  | make =>
    obtain ⟨_,_,_,_,core,o,g,-⟩ := w.decompose
    cases core with
    | @app _ _ a _ _ _ _ d v =>
      obtain ⟨_,op⟩ := Redirect.lookupArrow d (p := y) rfl
      have z := Overlap.remove v
      have f : Respects y a.input := fun _ => freshMaker lo p op z
      have h := marked lo c z
      exact ⟨_,h.1,trimInput (z.trim c.trim),f,finishMark g f (Redirect.replay o
        (.app (Redirect.replay op (p.forget.shift c.clean)) h.2))⟩
  | fn _ ih =>
    obtain ⟨_,_,_,_,core,o,g,-⟩ := w.decompose
    cases core with
    | app d v =>
      obtain ⟨a,cl,ma,f,h⟩ := ih p d
      exact ⟨a,cl,ma,f,finishMark g f (Redirect.replay o
        (.app h ((Overlap.remove v).forget.shift c.clean)))⟩
  | arg _ ih =>
    obtain ⟨_,_,_,_,core,o,g,-⟩ := w.decompose
    cases core with
    | app d v =>
      obtain ⟨a,cl,ma,f,h⟩ := ih p v
      exact ⟨a,cl,ma,f,finishMark g f (Redirect.replay o
        (.app ((Overlap.remove d).forget.shift c.clean) h))⟩

end FrontierResearch.ScopePath
