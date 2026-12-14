import FrontierResearch.JointSupplyOrigin

namespace FrontierResearch.JointSupply
open Term

/-- A plain name is a value. At a function name record the common
head and application count of the first inputs, in the current scope. -/
abbrev Modes (m : Nat) := Fin m → Option (Fin m × Nat)

def plain (m) : Modes m := fun _ => none

def extend (s : Modes m) (x : Option (Fin m × Nat)) : Modes (m+1) :=
  push (x.map fun p => (p.1.succ,p.2))
    (fun i => (s i).map fun p => (p.1.succ,p.2))

/-- A purely syntactic translation. At a function binding choose an
actual first call whose argument comes from the surrounding scope.
In the graph, bind the common result once. At each call retain its
actual argument as a local obligation and refer to the shared result. -/
inductive Compile : {m : Nat} → Modes m → Term → Expr m → Prop where
  | slot {s : Modes m} {i : Fin m} : s i = none → Compile s (.var i.val) (.slot i)
  | later : Compile s t u → Compile s t.discard (.later u)
  | join : Compile s f x → Compile s t y → Compile s (.app f t) (.join x y)
  | bind : Compile s a x → Compile (extend s none) t y →
      Compile s (.app (.lam t) a) (.bind x y)
  | call {s : Modes m} {i : Fin m} : s i = some (r,d) →
      Compile s a x → Origin x r d →
      Compile s (.app (.var i.val) a) (.bind x (.slot i.succ))
  | fn : Compile s a x → Origin x r d →
      Compile (extend s none) b y → Origin y j k →
      Overlap.Find (.app (.var 0) a.shift) t →
      Compile (extend s (some (r,d))) t z →
      Compile s (.app (.lam t) (.lam b)) (.bind (.bind x y) z)

theorem underNames (m) : under (names m) = names (m+1) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [under,names,shift,ren]

theorem extendPlain (m) : extend (plain m) none = plain (m+1) := by
  funext i
  cases i using Fin.cases <;> simp [extend,plain]

/-- Every expression of the core grammar compiles without any special
function rule, including hidden or unused local arguments. -/
theorem identity (t : Expr m) : Compile (plain m) (t.term (names m)) t := by
  induction t with
  | slot i => exact Compile.slot (s := plain _) rfl
  | later _ ih => exact .later ih
  | join _ _ x y => exact .join x y
  | bind _ _ x y =>
    rw [Expr.term,underNames]
    apply Compile.bind x
    rwa [extendPlain]

/-- Original syntax on the left, a list of expressions on the right. -/
def original (m : Nat) (r : Nat → Nat) (ts : List Term) :=
  Overlap.block m (fun i => first (r i))
    (.lam (ts.foldr (fun t f => .app f t.shift) (.var 0)))

inductive Compiled (m : Nat) : List Term → List (Expr m) → Prop where
  | nil : Compiled m [] []
  | cons : Compile (plain m) t e → Compiled m ts es → Compiled m (t::ts) (e::es)

end FrontierResearch.JointSupply
