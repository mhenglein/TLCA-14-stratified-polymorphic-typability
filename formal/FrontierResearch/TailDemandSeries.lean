import FrontierResearch.LateCallExact

namespace FrontierResearch.TailDemand
open Span

/-- An intermediate witness for propagation. Positions count inputs
from zero. A comparison sends all required positions forward and
sends them back at offsets at least n−1. -/
structure Series where
  height : Nat
  hit : Nat → Prop

def Series.drop (a : Series) (j : Nat) : Series :=
  ⟨a.height - j, fun i => a.hit (j+i)⟩

def Series.Long (k : Nat) (a : Series) :=
  k+1 ≤ a.height ∧ ∀ i, a.hit i → i+(k+1) ≤ a.height

structure Link (n : Nat) (a b : Series) : Prop where
  eq : a.height = b.height
  send : ∀ d, a.hit d → b.hit d
  back : ∀ d, n ≤ d+1 → b.hit d → a.hit d

theorem Link.refl (n) (a : Series) : Link n a a :=
  ⟨rfl,fun _ => id,fun _ _ => id⟩

theorem Link.trans (u : Link n a b) (v : Link n b c) : Link n a c :=
  ⟨u.eq.trans v.eq,fun i h => v.send _ (u.send i h),fun i l h => u.back i l (v.back i l h)⟩

theorem Link.drop (u : Link n a b) (j : Nat) : Link n (a.drop j) (b.drop j) :=
  ⟨congrArg (· - j) u.eq,fun i => u.send (j+i),fun i l => u.back (j+i) (by omega)⟩

/-- Every subtree occurrence has its own series. A slot starts all its uses at a common series. -/
inductive Read (n k : Nat) (a : Fin m → Series) : Tree m → Series → Prop where
  | slot : Series.Long k b → Link n (a i) b → Read n k a (.slot i) b
  | later : Series.Long k b → Read n k a t u → Link n u (b.drop 1) → Read n k a (.later t) b
  | join : Series.Long k b → Read n k a f u → Read n k a t v → Link n (u.drop 1) b →
      (u.hit 0 → Link n v (u.drop (k+1))) → Read n k a (.join f t) b

theorem Read.change (v : Read n k a t u) (l : Link n u w) (p : w.Long k) : Read n k a t w := by
  cases v with
  | slot _ q => exact .slot p (q.trans l)
  | later _ d q => exact .later p d (q.trans (l.drop 1))
  | join _ f t q h => exact .join p f t (q.trans l) h

def Possible (n k : Nat) (ts : List (Tree m)) :=
  ∃ a : Fin m → Series, (∀ i, (a i).Long k ∧ (a i).hit 0) ∧
    ∀ t ∈ ts, ∃ b, Read n k a t b

end FrontierResearch.TailDemand
