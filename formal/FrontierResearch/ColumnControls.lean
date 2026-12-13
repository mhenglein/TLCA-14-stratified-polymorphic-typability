import FrontierResearch.ColumnExact

namespace FrontierResearch.Column
open Term

theorem widen (h : Scoped 0 t) (d : Nat) : Scoped d t := by
  have g := h.ren (ρ := id) (k := d) (by simp)
  rwa [renId] at g

theorem closed (m r k : Nat) (u v : List Bool) : Scoped 0 (test m r k u v) := by
  have row : ∀ f, Scoped 1 f → ∀ l, Scoped 1 (feed m f l) := by
    intro f h l
    induction l generalizing f with
    | nil => exact h
    | cons _ _ ih => exact ih _ ⟨h,widen (itemClosed _ _) _⟩
  refine ⟨⟨row (.var 0) Nat.zero_lt_one u,row (.var 0) Nat.zero_lt_one v⟩,?_⟩
  induction r with
  | zero => exact Silent.firstScoped _
  | succ r ih => exact widen ih _

/-- The calls agree at the first column only. Move the selected
binder link by one, keeping the two rows and selector arity fixed. -/
def exampleTerm (r k : Nat) :=
  test 2 r k [false,false,true] [false,true,false]

theorem controls :
    Typable 2 (exampleTerm 0 2) ∧ ¬ Typable 2 (exampleTerm 1 1) ∧
    Typable 3 (exampleTerm 1 1) ∧ Typable 2 (exampleTerm 2 0) ∧
    ∀ p u, Beta (exampleTerm 1 1) p u → Typable 0 u := by
  refine ⟨joined (by decide) 2 [] [false,true] [] [true,false] rfl rfl false,?_,
    separate (by decide) 2 [false] [true] [false] [false] rfl rfl false true (by decide),
    separate (by decide) 2 [false,false] [] [false,true] [] rfl rfl true false (by decide),?_⟩
  · intro d
    exact Bool.false_ne_true (necessary [false] [true] [false] [false] rfl rfl
      (m := 2) (n := 2) (i := false) (j := true) (by decide) (by decide) d)
  · intro p u b
    exact after 2 [false] [true] [false] [false] rfl rfl false true b

end FrontierResearch.Column
