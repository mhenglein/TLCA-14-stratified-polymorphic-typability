import FrontierResearch.MixedCloseForest

namespace FrontierResearch.MixedClose
open Span TailClose MixedLower

structure Input where
  n : Nat
  m : Nat
  s : Nat → Nat
  B : Nat
  rs : List Rule

/-- The common constructor uses a placeholder for input gaps.
Only a reached operator determines the actual gap. -/
def gap (r : Rule) (k : Nat) : Nat := if r.kind = .input then k+1 else r.gap

/-- First closure. A mark has an actual origin arity j+1. -/
inductive Mark (x : Input) : Nat → Nat → Nat → Prop where
  | seed : i < x.m → Mark x i 0 (x.s i)
  | up {r : Rule} : r ∈ x.rs → (r.kind = .input → Mark x r.high 0 k) →
      r.Up x.n d → d ≤ x.B → Mark x r.low d j → Mark x r.high (gap r k+d) j
  | down {r : Rule} : r ∈ x.rs → (r.kind = .input → Mark x r.high 0 k) →
      r.Down x.n d → gap r k+d ≤ x.B → Mark x r.high (gap r k+d) j → Mark x r.low d j

def Active (x : Input) (r : Rule) (k : Nat) :=
  r ∈ x.rs ∧ (r.kind = .input → Mark x r.high 0 k)

/-- Second closure. An input is used at any reached call.
Only marked positions participate in its propagation. -/
inductive Need (x : Input) : Nat → Nat → Prop where
  | call {r : Rule} : Active x r k → r.kind = .input → Need x r.high 0
  | up {r : Rule} : Active x r k → Need x r.low d →
      Mark x r.high (gap r k+d) j → Need x r.high (gap r k+d)
  | down {r : Rule} : Active x r k → Need x r.high (gap r k+d) →
      Mark x r.low d j → Need x r.low d

def Unique (x : Input) :=
  ∀ i d j k, Need x i d → Mark x i d j → Mark x i d k → j = k

def graph (x : Input) (N : Nat) : Graph N :=
  fun i j g => ∃ r k, Active x r k ∧ i.val = r.high ∧ j.val = r.low ∧ g = gap r k

def Pass (x : Input) (N : Nat) := Span.Quiet (graph x N) ∧ Unique x

def maximum (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => max (s m) (maximum s m)

def data (n : Nat) (s : Nat → Nat) (ts : List (Tree m)) : Input :=
  ⟨n,m,s,limit (maximum s m) (m+count ts),forest 0 m ts⟩

def test (n : Nat) (s : Nat → Nat) (ts : List (Tree m)) :=
  Pass (data n s ts) (m+count ts)

end FrontierResearch.MixedClose
