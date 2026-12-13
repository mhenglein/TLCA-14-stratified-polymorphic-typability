import FrontierResearch.TailEta
import FrontierResearch.ColumnExact

namespace FrontierResearch.Tail
open Term Ty Uniform Column Switch

theorem criterion (n m : Nat) :
    Joint n dup ident (constant m) ↔ m = 0 ∧ 3 ≤ n := by
  cases m with
  | zero => exact (etaCriterion n 0).trans (and_iff_right rfl).symm
  | succ m => exact iff_of_false (impossible (Nat.succ_pos _)) (fun p => Nat.succ_ne_zero _ p.1)

abbrev code := scheme 0

theorem codeClosed : Closed code := (entries 0 0).1.closed (by simp [Clean])

theorem atCode (l w : List Bool) (j : Bool) (pos : 2 ≤ n)
    (h : Deriv n Γ f (waitFor l.length (.arr code (waitFor w.length code)))) :
    Deriv n Γ (feed 0 f (l ++ j :: w)) code := by
  rw [feedAppend,feed]
  have c : Closed (.arr code (waitFor w.length code)) := ⟨codeClosed,waitClosed _ codeClosed⟩
  have d : Deriv n [] (item 0 j) code := by
    cases j
    · exact (entries n 0).1
    · exact (entries n 0).2
  have v := d.move (Δ := Γ) (ρ := id) (by simp [Clean]) (by simp)
  rw [renId] at v
  exact skipRow pos codeClosed 0 w (.app (skipRow pos c 0 l h) v)

theorem exceptional (pos : 3 ≤ n) (l w l' w' : List Bool)
    (el : l.length = l'.length) (ew : w.length = w'.length) (i j : Bool) :
    Typable n (Column.test 0 l.length w.length (l ++ i :: w) (l' ++ j :: w')) := by
  have g : Clean (.scope 0) [] := by simp [Clean]
  have s := waitPrefix (monoFirst (n := n) w.length g codeClosed) g l.length
  let a := waitFor l.length (.arr code (waitFor w.length code))
  have p : 2 ≤ n := by omega
  have x : Deriv n [a] (.var 0) a := .var rfl
  have u := atCode l w i p x
  have v := atCode (f := .var 0) (Γ := [a]) l' w' j p (by rw [← el,← ew]; exact x)
  have c : Closed (.atom 0) := True.intro
  have f := specialize (j := 0) pos u (a := endo (.atom 0)) ⟨c,c⟩
  have y := specialize (j := 0) pos v (a := .atom 0) c
  exact ⟨_,_,g,.app (.lam (s.closed g) (.app f y)) s⟩

/-- All parameters are free. The only extra exception is the constant
returning I, where agreement ceases to matter already at order three. -/
theorem compareCalls (pos : 2 ≤ n) (m : Nat) (l w l' w' : List Bool)
    (el : l.length = l'.length) (ew : w.length = w'.length) (i j : Bool) :
    let t := Column.test m l.length w.length (l ++ i :: w) (l' ++ j :: w')
    Typable n t ↔ sameAnswer t ∨ w.length + 2 ≤ n ∨ (m = 0 ∧ 3 ≤ n) := by
  dsimp only
  rw [answer m l w l' w' el ew]
  constructor
  · intro h
    by_cases high : w.length+2 ≤ n
    · exact .inr (.inl high)
    have d := joint l w l' w' el ew (by omega) h
    cases i <;> cases j
    · exact .inl rfl
    · exact .inr (.inr ((Tail.criterion n m).mp d))
    · exact .inr (.inr ((Tail.criterion n m).mp d.swap))
    · exact .inl rfl
  · rintro (rfl | h | ⟨rfl,h⟩)
    · exact joined pos m l w l' w' el ew _
    · exact separate pos m l w l' w' el ew _ _ h
    · exact exceptional h l w l' w' el ew i j

/-- If more lambdas enclose the returned call than arguments are
supplied to its head, sharing forces the arity threshold.
The trailing arguments may be arbitrary and can read the enclosing variable. -/
theorem hidden (pos : 2 ≤ n) (ret : ReturnCall 0 k m x) (less : k < m) (r : Nat) :
    Typable n (Switch.test r dup ident (.lam (.lam x))) ↔
    r+2 ≤ n ∧ Typable n (.app dup (.lam (.lam x))) := by
  by_cases h : r+2 ≤ n
  · have idT : Typable n ident := ⟨[],_,by simp [Clean],projectionType 0 n⟩
    rw [independent h,and_iff_right h,and_iff_right idT]
  · rw [Uniform.criterion pos (by omega)]
    exact iff_of_false (barrier ret less) (fun g => h g.1)

theorem controls :
    Typable 3 (Column.test 0 0 3 [false,false,false,false] [true,false,false,false]) ∧
    ¬ Typable 3 (Column.test 1 0 3 [false,false,false,false] [true,false,false,false]) ∧
    Typable 5 (Column.test 1 0 3 [false,false,false,false] [true,false,false,false]) := by
  let l := [false,false,false]
  refine ⟨exceptional (by decide) [] l [] l rfl rfl false true, ?_,
    separate (by decide) 1 [] l [] l rfl rfl false true (by decide)⟩
  intro h
  exact Tail.impossible (m := 1) (by decide) (joint (n := 3) (m := 1) (i := false) (j := true)
    [] l [] l rfl rfl (by decide) h)

end FrontierResearch.Tail
