import FrontierResearch.OverlapControls

namespace FrontierResearch.LastInput
open Span Span.Tree Reserve

/-- Each middle position is an arbitrary delayed slot. A list
computed with parameter p consults exactly positions 0 through p-1. -/
structure Tail (m : Nat) where
  start : Tree m
  mid : Nat → Fin m × Nat
  last : Tree m

def Tail.ok (t : Tail m) := t.start.Nested ∧ t.last.Nested

def Tail.arg (t : Tail m) (j : Nat) := pad (t.mid j).2 (.slot (t.mid j).1)

def Tail.feed (t : Tail m) : Nat → Tree m → Tree m
  | 0,f => f
  | j+1,f => .join (t.feed j f) (t.arg j)

def Tail.long (p : Nat) (y : Fin m) (t : Tail m) :=
  Tree.join (t.feed p (.join (.slot y) t.start)) t.last

def Tail.split (y x : Fin m) (t : Tail m) : List (Tree m) :=
  [.join (.slot y) t.start, .join (.slot x) t.last]

def pair (k : Nat) (r y x : Fin m) : List (Tree m) :=
  [.join (.slot r) (.slot y), .join (.slot r) (pad k (.slot x))]

def before (p : Nat) (r y x : Fin m) (ts : List (Tail m)) : List (Tree m) :=
  pair (p+1) r y x ++ ts.map (Tail.long p y)

def after (p : Nat) (r y x : Fin m) (ts : List (Tail m)) : List (Tree m) :=
  pair (p+1) r y x ++ ts.flatMap (Tail.split y x)

theorem nestedPad (d) (i : Fin m) : (pad d (.slot i)).Nested := by
  induction d with
  | zero => exact .slot
  | succ d ih => exact .later ih

theorem nestedList {ts : List (Tail m)} (v : ∀ t ∈ ts, t.ok) (e : w ∈ after p r y x ts) :
    w.Nested := by
  rcases List.mem_append.mp e with l | j
  · simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl | rfl
    · exact .take .slot
    · exact .take (nestedPad _ _)
  obtain ⟨t,z,q⟩ := List.mem_flatMap.mp j
  simp only [Tail.split,List.mem_cons,List.not_mem_nil,or_false] at q
  rcases q with rfl | rfl
  · exact .take (v t z).1
  · exact .take (v t z).2

end FrontierResearch.LastInput
