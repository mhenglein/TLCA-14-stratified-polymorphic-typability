import FrontierResearch.ThirdNormal

namespace FrontierResearch.Third
open Ty Term Uniform Relay Switch

theorem powerType (k : Nat) : Deriv n [.atom x,.arr (.atom x) (.atom x)] (power k) (.atom x) := by
  induction k with
  | zero => exact .var rfl
  | succ k ih => exact .app (a := .atom x) (.var rfl) ih

theorem churchType (n k : Nat) : Deriv n [] (church k) (Tail.scheme 0) := by
  have c : Closed (.atom 0) := True.intro
  exact Tail.quantify (.lam (a := .arr (.atom 0) (.atom 0)) ⟨c,c⟩ (.lam c (powerType k)))

/-- The same input code admits every iteration count. -/
theorem admits (d : Deriv 3 [] v (Tail.scheme 0)) : Joint 3 dup ident v := by
  have c : Closed (.atom 0) := True.intro
  have g : Clean (.scope 0) [] := by simp [Clean]
  have x : Deriv 3 [Tail.scheme 0] (.var 0) (Tail.scheme 0) := .var rfl
  have f := Tail.specialize (j := 0) (by decide) x (a := Tail.endo (.atom 0)) ⟨c,c⟩
  have u := Tail.specialize (j := 0) (by decide) x c
  exact ⟨[],_,_,g,.lam (d.closed g) (.app f u),(Tail.entries _ _).1,d⟩

theorem partners (c : Scoped 0 v) (f : Final v) :
    Joint 3 dup ident v ↔ v = ident ∨ ∃ k, v = church k := by
  refine ⟨classify c f,?_⟩
  rintro (rfl | ⟨k,rfl⟩)
  · exact admits (Tail.entries _ _).1
  · exact admits (churchType 3 k)

theorem atThree (c : Scoped 0 v) (f : Final v) (k : Nat) :
    Typable 3 (test (k+2) dup ident v) ↔ v = ident ∨ ∃ j, v = church j := by
  rw [Uniform.criterion (by decide) (by omega),partners c f]

theorem powerNormal (k : Nat) : Scoped 2 (power k) ∧ Final (power k) := by
  induction k with
  | zero => exact ⟨Nat.zero_lt_succ 1,Final.var⟩
  | succ k ih =>
    refine ⟨⟨Nat.lt_succ_self 1,ih.1⟩,?_⟩
    intro p v b
    rw [power] at b
    cases b with
    | fn w => exact Final.var w
    | arg w => exact ih.2 w

theorem numeralOrders (k j : Nat) :
    ¬ Typable 2 (test (k+2) dup ident (church j)) ∧
    Typable 3 (test (k+2) dup ident (church j)) := by
  have c : Scoped 0 (church j) := (powerNormal j).1
  have f : Final (church j) := (powerNormal j).2.lam.lam
  rw [HeadBalance.atTwo c f,atThree c f]
  exact ⟨(fun e => by cases e),.inr ⟨j,rfl⟩⟩

def flip := Term.lam (.lam (.app (.var 0) (.var 1)))

theorem controls :
    Typable 3 (test 2 dup ident ident) ∧
    Typable 3 (test 2 dup ident (church 0)) ∧
    Typable 3 (test 2 dup ident (church 2)) ∧
    ¬ Typable 3 (test 2 dup ident flip) := by
  have c : Scoped 0 flip := ⟨Nat.zero_lt_succ 1,Nat.lt_succ_self 1⟩
  have f : Final flip := (Final.var.app Final.var rfl).lam.lam
  refine ⟨(twin _ (by decide)).mpr ((identityDup _).mpr (by decide)),
    (numeralOrders 0 0).2,(numeralOrders 0 2).2,?_⟩
  rw [atThree c f 0]
  rintro (e | ⟨j,e⟩)
  · cases e
  · cases j <;> cases e

end FrontierResearch.Third
