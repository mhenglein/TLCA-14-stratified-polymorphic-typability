import FrontierResearch.TailBuildExact

namespace FrontierResearch.TailClose
open Span TailDemand

/-- Every comparison matches (low,0) with (high,gap).
Only a result comparison sends requirements from high to low by default.
A first-input comparison needs position zero of high. -/
inductive Kind where
  | plain | result | input
  deriving DecidableEq

structure Rule where
  low : Nat
  high : Nat
  gap : Nat
  kind : Kind

def Rule.Up (r : Rule) (n d : Nat) := r.kind ≠ .result ∨ n ≤ d+1
def Rule.Down (r : Rule) (n d : Nat) := r.kind = .result ∨ n ≤ d+1

def size : Tree m → Nat
  | .slot _ => 1
  | .later t => 1 + size t
  | .join f a => 1 + size f + size a

def count : List (Tree m) → Nat
  | [] => 0
  | t :: ts => size t + count ts

/-- Preorder. Each use has its own vertex. Slots are numbered below m. -/
def rules (k b : Nat) : Tree m → List Rule
  | .slot i => [⟨i.val,b,0,.plain⟩]
  | .later t => ⟨b+1,b,1,.plain⟩ :: rules k (b+1) t
  | .join f a => ⟨b,b+1,1,.result⟩ :: ⟨b+1+size f,b+1,k+1,.input⟩ ::
      (rules k (b+1) f ++ rules k (b+1+size f) a)

def forest (k b : Nat) : List (Tree m) → List Rule
  | [] => []
  | t :: ts => rules k b t ++ forest k (b+size t) ts

/-- Least closure. Permit one last step out of the expansion range B.
A guard is itself an earlier reachability proof. -/
inductive Reach (n m B : Nat) (rs : List Rule) : Nat → Nat → Prop where
  | seed : i < m → Reach n m B rs i 0
  | up {r : Rule} : r ∈ rs → (r.kind = .input → Reach n m B rs r.high 0) →
      r.Up n d → d ≤ B → Reach n m B rs r.low d → Reach n m B rs r.high (r.gap+d)
  | down {r : Rule} : r ∈ rs → (r.kind = .input → Reach n m B rs r.high 0) →
      r.Down n d → r.gap+d ≤ B → Reach n m B rs r.high (r.gap+d) → Reach n m B rs r.low d

def active (n m B N : Nat) (rs : List Rule) : Graph N :=
  fun i j g => ∃ r ∈ rs, (r.kind = .input → Reach n m B rs r.high 0) ∧
    i.val = r.high ∧ j.val = r.low ∧ g = r.gap

def limit (k N : Nat) := (N-1)*(k+1)

def test (n k : Nat) (ts : List (Tree m)) :=
  let N := m + count ts
  k+2 ≤ n ∨ Span.Quiet (active n m (limit k N) N (forest k m ts))

end FrontierResearch.TailClose
