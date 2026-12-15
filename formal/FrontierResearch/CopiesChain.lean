import FrontierResearch.CopiesInput

namespace FrontierResearch.Copies
open Ty Term Overlay

/-- A set of slots that hits each listed group and contains neither end
together with the other end of a conflict. Lists may repeat or be empty. -/
def IndependentHit (cs : List (List (Fin m))) (es : List (Fin m × Fin m)) :=
  ∃ S : Fin m → Prop, (∀ c ∈ cs, ∃ i ∈ c, S i) ∧ ∀ e ∈ es, S e.1 → ¬ S e.2

/-- Ignore r arguments, then use the original variable o. -/
def dummy (r o : Nat) := wrap r (.var (o+r))

/-- Under d+1 new abstractions, the predecessor is always index 0.
The last test compares it with a delayed copy of itself. -/
def chain (k d : Nat) : List (Fin m) → Term
  | [] => gate k (.var 0) (.lam (.var 1))
  | i :: is => .app
    (gate k (.var (i.val+d+1))
      (.lam (guardTerm (.var 1) (chain k (d+1) is))))
    (dummy k (m+d+1))

/-- Share the initial value even when the group is empty. -/
def groupTest (k : Nat) (c : List (Fin m)) :=
  Term.app (.lam (chain k 0 c)) (dummy (k+1) m)

def conflictTest (e : Fin m × Fin m) :=
  Term.app (.var e.2.val) (.app (.var e.1.val) (.var m))

def requests (k : Nat) (cs : List (List (Fin m))) (es : List (Fin m × Fin m)) :=
  cs.map (groupTest k) ++ es.map conflictTest

/-- The only suppliers in this block are copies of the same identity. -/
def hitTerm (k : Nat) (cs : List (List (Fin m))) (es : List (Fin m × Fin m)) : Term :=
  .lam (Overlap.block m (fun _ => ident) (row (requests k cs es)))

end FrontierResearch.Copies
