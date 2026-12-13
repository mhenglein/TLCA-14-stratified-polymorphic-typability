import FrontierResearch.BindingReceiver

namespace FrontierResearch.Binding
open Term Ty Switch

/-- All j inner binders take the same polymorphic identity type. -/
def inputs : Nat → Ty
  | 0 => selector 0
  | j+1 => .arr (selector 0) (inputs j)

theorem inputsClosed (j : Nat) : Closed (inputs j) := by
  induction j with
  | zero => exact selectorClosed 0
  | succ _ ih => exact ⟨selectorClosed 0,ih⟩

theorem bindInputs (j : Nat) (d : Deriv 2 (List.replicate j (selector 0) ++ Γ) t (selector 0)) :
    Deriv 2 Γ (wrap j t) (inputs j) := by
  induction j generalizing Γ with
  | zero => exact d
  | succ j ih =>
    apply Deriv.lam (selectorClosed 0)
    apply ih
    rwa [List.replicate_succ' (n := j),List.append_assoc,List.singleton_append] at d

theorem typeV (lt : i < j) :
    Deriv 2 [] (V i j) (.arr (.arr (selector 0) (selector 0)) (inputs j)) := by
  apply Deriv.lam (a := .arr (selector 0) (selector 0)) ⟨selectorClosed 0,selectorClosed 0⟩
  apply bindInputs
  refine Deriv.app (a := selector 0) (.var ?_) (.var ?_)
  · simp
  · rw [List.getElem?_append_left (by simpa using lt)]
    simp [lt]

theorem feedInputs (j : Nat) (d : Deriv 2 Γ t (inputs j)) (i : Deriv 2 Γ ident (selector 0)) :
    Deriv 2 Γ (trail j t) (selector 0) := by
  induction j generalizing t with
  | zero => exact d
  | succ j ih => exact ih (.app d i)

/-- Type the unreduced program directly. There is no appeal to expansion. -/
theorem good (k : Nat) (lt : i < j) : Typable 2 (.app (receiver k j) (V i j)) := by
  let a := selector 0
  let g := Ty.arr (.arr a a) (inputs j)
  have cg : Closed g := ⟨⟨selectorClosed 0,selectorClosed 0⟩,inputsClosed j⟩
  have proj (r : Nat) : Deriv 2 [g] (first r) (selector r) := by
    have d := (projectionType r 2).shift (b := g) (by simp [Clean])
    rwa [Term.shift,firstRen] at d
  have z : Deriv 2 [a,g] (.var 0) (selector 0) := .var rfl
  have dd : Deriv 2 [g] dup (.arr a a) :=
    .lam (selectorClosed 0) (.app (startCall z (by decide) (selectorClosed 0)) z)
  have call := feedInputs j (Deriv.app (f := .var 0) (.var (by rfl)) dd) (proj 0)
  exact ⟨[],selector k,by simp [Clean],
    .app (.lam cg (.app (startCall call (by decide) (selectorClosed k)) (proj k))) (typeV lt)⟩

end FrontierResearch.Binding
