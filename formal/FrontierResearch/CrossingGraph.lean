import FrontierResearch.CrossingBoundary
import FrontierResearch.OverlayExamples

namespace FrontierResearch.Crossing
open Term Ty Only Relay Overlay JointSupply

/-- Source syntax only. A mixed pair of thresholds has no pair rule. -/
inductive Cut (n : Nat) : Term → Term → Prop where
  | single : n ≤ j+1 → n ≤ k+1 → Cut n (linked k j e s) (e.plug (s.fold j id))
  | spread : n ≤ j+1 → k+2 ≤ n → Cut n (linked k j e s) (s.fold j e.plug)
  | bind {s : Family α} : n ≤ j+1 → n ≤ k+1 →
      Cut n (network k j s B U) (common j s B U)
  | localize {s : Family α} : n ≤ j+1 → k+2 ≤ n →
      Cut n (network k j s B U) (s.fold j fun i => localResult (B i) (U i))
  | collect {s : Family α} : n ≤ j+1 → n ≤ k+1 → n ≤ l+1 →
      Cut n (both k l j s H U) (.app (s.fold j H) (s.fold j U))
  | separate {s : Family α} : n ≤ j+1 → k+2 ≤ n → l+2 ≤ n →
      Cut n (both k l j s H U) (s.fold j fun i => .app (H i) (U i))
  | collapse : n ≤ j+1 → Cut n (gate j t t) t

theorem Cut.exact (pos : 2 ≤ n) (d : Cut n t u) : Equal n t u := by
  cases d with
  | single a b => exact locked pos a b
  | spread a b => exact free pos a b
  | bind a b => exact commonScope pos a b
  | localize a b => exact localScope pos a b
  | collect a b c => exact pairLocked pos a b c
  | separate a b c => exact pairFree pos a b c
  | collapse a => exact repeatOne pos a

/-- A finite certificate. There is no assumption that arbitrary inputs
have a certificate ending in a compiled row. -/
inductive Path (n : Nat) : Term → Term → Prop where
  | done : Path n t t
  | step (f : Context) : Cut n t u → Path n (f.fill u) v → Path n (f.fill t) v

theorem Path.exact (pos : 2 ≤ n) (h : Path n t u) : Equal n t u := by
  induction h with
  | done => exact fun _ _ _ _ => Iff.rfl
  | step f d _ ih => exact ((d.exact pos).frame f).trans ih

theorem criterion {r : Nat → Nat} (pos : 2 ≤ n) (h : Path n z w)
    (s : Prep n w (Word.give m t (fun i => first (r i)))) (b : Tree n m t ts)
    (e : Expand n m ts us) (d : Compiled (n-2) m us es) (l : ∀ i, i < m → n ≤ r i+1) :
    Typable n z ↔ JointSupply.test n r es :=
  ((h.exact pos).same .hole).trans (graph pos s b e d l)

def duplicate (k : Nat) (h u : Term) := both k k k two (fun _ => h) (fun _ => u)

theorem examplePath (le : n ≤ k+1) (h u : Term) :
    Path n (duplicate k h u) (.app h u) := by
  refine .step .hole (.collect (s := two) (H := fun _ => h) (U := fun _ => u) le le le) ?_
  exact .step (.fn .hole (gate k u u)) (.collapse le)
    (.step (.arg h .hole) (.collapse le) .done)

def instanceAt (k i : Nat) :=
  duplicate k (Word.give 2 (gate k
    (wrap 3 (row [useAt 0 (gate k (.var 1) (.var 2))]))
    (wrap 3 (row [useAt i (.var 2)]))) (fun _ => first k)) (first k)

theorem instanceIff (pos : 2 ≤ n) (le : n ≤ k+1) (h : i < 3) :
    Typable n (instanceAt k i) ↔ Difference.Quiet [(0,1),(0,2),(i,2)] := by
  exact ((Path.exact pos (examplePath le _ _)).same .hole).trans (exampleIff pos le h)

theorem controls (pos : 2 ≤ n) (le : n ≤ k+1) :
    Typable n (instanceAt k 0) ∧ ¬ Typable n (instanceAt k 1) := by
  obtain ⟨a,b⟩ := examplePair pos le
  exact ⟨((Path.exact pos (examplePath le _ _)).same .hole).mpr a,
    fun d => b (((Path.exact pos (examplePath le _ _)).same .hole).mp d)⟩

end FrontierResearch.Crossing
