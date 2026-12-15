import FrontierResearch.CopiesMasks

namespace FrontierResearch.Copies
open Ty Term Overlay

/-! A fan-in two monotone Boolean circuit. The next gate may read
any earlier wire, so this counts a shared subcircuit only once. -/

inductive Pin (I : Type) where
  | bit (i : I)
  | const (b : Bool)

def Pin.value (x : I → Bool) : Pin I → Bool
  | .bit i => x i
  | .const b => b

inductive Wire (I : Type) (d : Nat) where
  | pin (a : Pin I)
  | earlier (i : Fin d)

def Wire.value (x : I → Bool) (old : Fin d → Bool) : Wire I d → Bool
  | .pin a => a.value x
  | .earlier i => old i

inductive Circuit (I : Type) : Nat → Type where
  | out (w : Wire I d) : Circuit I d
  | gate (both : Bool) (a b : Wire I d) (tail : Circuit I (d+1)) : Circuit I d

def combine (both l r : Bool) := if both then l && r else l || r

def Circuit.eval (x : I → Bool) : {d : Nat} → Circuit I d → (Fin d → Bool) → Bool
  | _,.out w,old => w.value x old
  | _,.gate both a b tail,old =>
    eval x tail (Fin.cases (combine both (a.value x old) (b.value x old)) old)

def Circuit.run (c : Circuit I 0) (x : I → Bool) := c.eval x Fin.elim0

def Circuit.gates : {d : Nat} → Circuit I d → Nat
  | _,.out _ => 0
  | _,.gate _ _ _ tail => tail.gates + 1

/-- A positive substitution for the complement of each source input. -/
def Wire.dual (p : I → Pin J) : Wire I d → Wire J d
  | .pin (.bit i) => .pin (p i)
  | .pin (.const b) => .pin (.const (!b))
  | .earlier i => .earlier i

def Circuit.dual (p : I → Pin J) : {d : Nat} → Circuit I d → Circuit J d
  | _,.out w => .out (w.dual p)
  | _,.gate both a b tail => .gate (!both) (a.dual p) (b.dual p) (dual p tail)

theorem dualGates (c : Circuit I d) (p : I → Pin J) : (c.dual p).gates = c.gates := by
  induction c <;> simp_all [Circuit.gates,Circuit.dual]

theorem dualWire (w : Wire I d) (p : I → Pin J) (x : J → Bool) (old : Fin d → Bool) :
    (w.dual p).value x (fun i => !old i) =
      !(w.value (fun i => !((p i).value x)) old) := by
  cases w with
  | earlier => rfl
  | pin a => cases a <;> simp [Wire.dual,Wire.value,Pin.value]

theorem dualCombine (b l r : Bool) :
    combine (!b) (!l) (!r) = !(combine b l r) := by
  cases b <;> cases l <;> cases r <;> rfl

theorem dualEval (c : Circuit I d) (p : I → Pin J) (x : J → Bool) (old : Fin d → Bool) :
    (c.dual p).eval x (fun i => !old i) =
      !(c.eval (fun i => !((p i).value x)) old) := by
  induction c with
  | out w => exact dualWire w p x old
  | gate both a b tail ih =>
    rw [Circuit.dual,Circuit.eval,Circuit.eval,dualWire,dualWire,dualCombine,← ih]
    apply congrArg
    funext i
    cases i using Fin.cases <;> rfl

/-- Repeated positions are harmless, a repeated vertex across positions
is forbidden, and all remaining permissions are graph input bits. -/
def allowed (e : Pair s m) : Pin (Fin m × Fin m) :=
  if e.1.1 = e.2.1 then .const true else
  if e.1.2 = e.2.2 then .const false else .bit (e.1.2,e.2.2)

theorem permitted (s : Nat) (g : Matrix m) :
    (fun e : Pair s m => !((allowed e).value g)) = missing s g := by
  funext e
  unfold allowed missing
  split
  · rfl
  · split <;> rfl

theorem dualRun (c : Circuit (Pair s m) 0) (g : Matrix m) :
    (c.dual allowed).run g = !(c.run (missing s g)) := by
  have e := dualEval c allowed g Fin.elim0
  rw [permitted] at e
  have z : (fun i : Fin 0 => !(Fin.elim0 i : Bool)) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  rw [z] at e
  exact e

/-- No complexity assumption: the same gate count suffices for a
monotone circuit for CLIQUE. The external circuit bound is separate. -/
theorem projectClique (n : Nat) (pos : 2 ≤ n) (c : Circuit (Pair s m) 0)
    (reject : ∀ mask, c.run mask = true ↔ ¬ Typable n (maskedTerm n mask)) :
    ∃ d : Circuit (Fin m × Fin m) 0, d.gates = c.gates ∧
      ∀ g : Matrix m, d.run g = true ↔ Clique s g := by
  refine ⟨c.dual allowed,dualGates _ _,fun g => ?_⟩
  have flip (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  rw [dualRun,flip,reject,maskedExact n pos]
  exact Classical.not_not

end FrontierResearch.Copies
