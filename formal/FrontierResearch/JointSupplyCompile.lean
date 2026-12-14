import FrontierResearch.JointSupplyOrigin
import FrontierResearch.JointSupplyRigid

namespace FrontierResearch.JointSupply
open Term

/-- The roles record only binding positions and application counts.
A function either shares a head comparison or reserves separate
positions for its input and result. The latter takes two indices. -/
inductive Role (α : Type) where
  | value
  | head (r : α) (d : Nat)
  | input (q : α)
  | spare

def Role.map (f : α → β) : Role α → Role β
  | .value => .value
  | .head r d => .head (f r) d
  | .input q => .input (f q)
  | .spare => .spare

abbrev Modes (m : Nat) := Fin m → Role (Fin m)

def plain (m) : Modes m := fun _ => .value

def extend (s : Modes m) (x : Role (Fin m)) : Modes (m+1) :=
  push (x.map Fin.succ) (fun i => (s i).map Fin.succ)

/-- Reserve 1 for the input of the new function and 0 for its result.
The actual receiver is shifted by one, so the old function name is
now at index 1. The extra index 0 is unavailable as an actual variable. -/
def double (s : Modes m) : Modes (m+2) :=
  push .spare (push (.input 0) (fun i => (s i).map (fun j => j.succ.succ)))

/-- An explicitly delayed argument, allowing zero delays at order two. -/
def delayed (d : Nat) (a : Term) := ∃ t, a = Shell.hold d t

/-- Pure syntax. The parameter p is the order minus two. At a function
binding choose an actual first call whose argument comes from the
surrounding scope. Every other argument stays in its original scope. -/
inductive Compile (p : Nat) : {m : Nat} → Modes m → Term → Expr m → Prop where
  | slot {s : Modes m} {i : Fin m} : s i = .value → Compile p s (.var i.val) (.slot i)
  | later : Compile p s t u → Compile p s t.discard (.later u)
  | join : Compile p s f x → Compile p s t y → Compile p s (.app f t) (.join x y)
  | bind : Compile p s a x → Compile p (extend s .value) t y →
      Compile p s (.app (.lam t) a) (.bind x y)
  | call {s : Modes m} {i : Fin m} : s i = .head r d →
      Compile p s a x → Origin x r d →
      Compile p s (.app (.var i.val) a) (.bind x (.slot i.succ))
  | fn : Compile p s a x → Origin x r d →
      Compile p (extend s .value) b y → Origin y j k → Loose y 0 →
      Overlap.Find (.app (.var 0) a.shift) t →
      Compile p (extend s (.head r d)) t z →
      Compile p s (.app (.lam t) (.lam b)) (.bind (.bind x y) z)
  | use {s : Modes m} {i : Fin m} : s i = .input j → Compile p s a x →
      delayed p a → Compile p s (.app (.var i.val) a) (.check i j x)
  | shared : Compile p s a x → delayed p a →
      Compile p (extend s .value) b y → Uses 0 (p+1) b →
      Overlap.Find (.app (.var 0) a.shift) t →
      Compile p (double s) t.shift z →
      Compile p s (.app (.lam t) (.lam b)) (.bind x (.bind y z))

theorem extendPlain (m) : extend (plain m) .value = plain (m+1) := by
  funext i
  cases i using Fin.cases <;> simp [extend,plain,Role.map]

/-- Original syntax on the left, a list of comparisons on the right. -/
def original (m : Nat) (r : Nat → Nat) (ts : List Term) :=
  Overlap.block m (fun i => first (r i))
    (.lam (ts.foldr (fun t f => .app f t.shift) (.var 0)))

inductive Compiled (p m : Nat) : List Term → List (Expr m) → Prop where
  | nil : Compiled p m [] []
  | cons : Compile p (plain m) t e → Compiled p m ts es → Compiled p m (t::ts) (e::es)

end FrontierResearch.JointSupply
