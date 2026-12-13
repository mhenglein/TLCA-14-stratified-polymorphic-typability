import FrontierResearch.FirstBlock

namespace FrontierResearch.Descent
open Ty Term Uniform Relay Third Switch Tail

/-- Inside λf.λx, apply f to the seed r times. -/
def iterate : Nat → Term → Term
  | 0, t => t
  | r+1, t => .app (.var 1) (iterate r t)

/-- The argument is the body after the first lambda. Each recursive
seed is itself a full abstraction. Every iteration count is positive. -/
inductive Nest : Nat → Term → Prop where
  | id : Nest 0 (.var 0)
  | numeral (r : Nat) : Nest 1 (.lam (iterate (r+1) (.var 0)))
  | wrap (r : Nat) : Nest j t → Nest (j+2) (.lam (iterate (r+1) (.lam t)))

theorem enterLast (r : Nat) (s : Follow 0 j t) :
    Follow 1 (j+2) (iterate (r+1) (.lam t)) := by
  induction r with
  | zero => exact .enter s
  | succ _ ih => exact .arg ih

theorem Nest.path (a : Nest j t) : Follow 0 j t := by
  induction a with
  | id => exact .stop
  | numeral => exact .body .call
  | wrap r _ ih => exact .body (enterLast r ih)

theorem iterateType (r : Nat) (s : Deriv n (a :: endo a :: Γ) t a) :
    Deriv n (a :: endo a :: Γ) (iterate r t) a := by
  induction r with
  | zero => exact s
  | succ _ ih => exact .app (a := a) (.var rfl) ih

/-- Every greater height works, even when the seed is under more binders.
No type instantiation occurs in the construction of the entry itself. -/
theorem Nest.lift (a : Nest j t) (le : j ≤ h) :
    Deriv n Γ (.lam t) (tower (h+1) (.atom 0)) := by
  have c : Closed (.atom 0) := True.intro
  induction a generalizing h Γ with
  | id => exact .lam (towerClosed h c) (.var rfl)
  | numeral r =>
    cases h with
    | zero => omega
    | succ h =>
      exact .lam (towerClosed (h+1) c)
        (.lam (towerClosed h c) (iterateType (r+1) (.var rfl)))
  | @wrap j t r _ ih =>
    cases h with
    | zero => omega
    | succ h =>
      cases h with
      | zero => omega
      | succ h =>
        exact .lam (towerClosed (h+2) c)
          (.lam (towerClosed (h+1) c) (iterateType (r+1) (ih (h := h) (by omega))))

def input (h : Nat) := Ty.all (tower (h+1) (.ref 0))

theorem Nest.close (a : Nest j t) (le : j ≤ h) : Deriv n [] (.lam t) (input h) := by
  have g : Clean (.fresh 0) [] := by simp [Clean]
  simpa [input,towerClose,Ty.close] using Deriv.gen g (a.lift (n := n) le)

theorem copyAt (le : h+2 ≤ n) (c : Closed a) :
    Deriv n [input h] (.var 0) (tower (h+1) a) := by
  have d : Deriv n [input h] (.var 0) (input h) := .var rfl
  have z : (tower (h+1) (.ref 0)).level 0 ≤ n := by rw [towerLevel]; exact le
  simpa [towerOpen,openAt] using Deriv.inst d z c

theorem share (a : Nest j u) (b : Nest l v) (x : j+2 ≤ n) (y : l+2 ≤ n) :
    Joint n dup (.lam u) (.lam v) := by
  let h := max j l
  have z : h+2 ≤ n := by unfold h; omega
  have c : Closed (.atom 0) := True.intro
  have g : Clean (.scope 0) [] := by simp [Clean]
  have i := a.close (n := n) (Nat.le_max_left j l)
  have f := copyAt z (a := endo (.atom 0)) ⟨c,c⟩
  rw [oneMore] at f
  exact ⟨[],input h,_,g,.lam (i.closed g) (.app f (copyAt z c)),i,b.close (Nat.le_max_right j l)⟩

theorem pairCost (a : Nest j u) (b : Nest l v) :
    Joint n dup (.lam u) (.lam v) ↔ j+2 ≤ n ∧ l+2 ≤ n := by
  refine ⟨?_,fun ⟨x,y⟩ => share a b x y⟩
  rintro ⟨Γ,A,B,c,d,f,g⟩
  exact ⟨barrier .here a.path ⟨Γ,B,c,.app d f⟩,barrier .here b.path ⟨Γ,B,c,.app d g⟩⟩

theorem dupCost (a : Nest j t) : Typable n (.app dup (.lam t)) ↔ j+2 ≤ n := by
  refine ⟨barrier .here a.path,fun x => ?_⟩
  obtain ⟨Γ,_,_,c,d,f,_⟩ := share a a x x
  exact ⟨Γ,_,c,.app d f⟩

/-- The right-hand cost is always charged. A short selector can
make the left-hand cost disappear, even for a much deeper input. -/
theorem testCost (a : Nest j u) (b : Nest l v) (k n : Nat) :
    Typable n (test k dup (.lam u) (.lam v)) ↔ l+2 ≤ n ∧ (k+2 ≤ n ∨ j+2 ≤ n) := by
  by_cases high : k+2 ≤ n
  · have t : Typable n (.lam u) := ⟨[],_,by simp [Clean],a.lift (Nat.le_refl j)⟩
    rw [independent high,dupCost b]
    simp [t,high]
  by_cases pos : 2 ≤ n
  · rw [Uniform.criterion pos (by omega),pairCost a b]
    omega
  · refine ⟨fun d => ?_,by omega⟩
    have jnt := common (n := 1) (by decide) (by omega)
      ((withoutWrapper (by decide)).mp (monotone (by omega) d))
    have z := ((pairCost a b).mp jnt).2
    omega

/-- An even cost and an odd cost. The right entry remains active
at width zero. At width three the outer iteration count can vary. -/
theorem boundaries (r : Nat) :
    let u := Term.lam (.lam (iterate (r+1) (.lam (.var 0))))
    let v := Term.lam (.lam (iterate 2 (.lam (.lam (iterate 3 (.var 0))))))
    ¬ Typable 3 (.app dup u) ∧ Typable 4 (.app dup u) ∧
    ¬ Typable 4 (test 3 dup v u) ∧ Typable 5 (test 3 dup v u) ∧
    Typable 4 (test 0 dup v u) ∧ ¬ Typable 4 (test 0 dup u v) ∧
    Typable 2 (.app dup (church 0)) := by
  dsimp only
  have a := Nest.wrap r .id
  have b := Nest.wrap 1 (.numeral 2)
  rw [dupCost a,dupCost a,testCost b a,testCost b a,testCost b a,testCost a b]
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    (constantDup 0 2).mpr (by decide)⟩

end FrontierResearch.Descent
