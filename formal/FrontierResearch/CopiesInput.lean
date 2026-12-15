import FrontierResearch.OverlayTree

namespace FrontierResearch.Copies
open Ty Term Overlay

/-! The translation uses only the pure term constructors and previously
defined untyped operations. The integer k is the number of ignored
inputs. We take k+1 equal to the tested order. -/

inductive Clause (ι : Type) where
  | exclude (i j : ι)
  | require (i j : ι)
  | branch (i j r : ι)
  deriving DecidableEq

def Holds (v : ι → Bool) : Clause ι → Prop
  | .exclude i j => v i = false ∨ v j = false
  | .require i j => v i = true ∨ v j = true
  | .branch i j r => v i = false ∨ v j = true ∨ v r = true

def Satisfies (v : ι → Bool) (cs : List (Clause ι)) := ∀ c ∈ cs, Holds v c

/-- Read a fresh copy from slot i, using the outside variable at o. -/
def read (k o i : Nat) := Switch.trail k (.app (.var i) (.var o))

/-- The argument t is already under the new binder. -/
def testFn (t : Term) := Term.lam (guardTerm ident t)

def outer (i : Nat) (t : Term) := Term.app (.var i) (testFn t)

def inner (k o i : Nat) (t : Term) :=
  Term.app (read k o i) (.lam (guardTerm (.var 0) t))

def probe (k o i : Nat) (u : Term) :=
  Term.app (gate k (read k o i) (testFn (.app (.var 0) u.shift))) ident

def checks (k o i : Nat) : List Term :=
  [outer i (.app (.var 0) (.var (o+1))),
   probe k o i (.var i), probe k o i (.lam (.var (i+1)))]

def pairCheck (k o i j : Nat) :=
  outer i (outer (j+1) (gate k (.app (.var 1) (.var (o+2))) (.app (.var 0) (.var (o+2)))))

def eitherCheck (k o i j : Nat) :=
  inner k o i (inner k (o+1) (j+1) (gate k (.var 1) (.var 0)))

def forkCheck (k o i j r : Nat) :=
  inner k o j (inner k (o+1) (r+1)
    (.app (gate k (read k (o+2) (i+2)) (testFn (guardTerm
      (.app (.var 0) (.var 2)) (.app (.var 0) (.var 1))))) ident))

def emit (k : Nat) : Clause (Fin m) → Term
  | .exclude i j => pairCheck k m i.val j.val
  | .require i j => eitherCheck k m i.val j.val
  | .branch i j r => forkCheck k m i.val j.val r.val

def entries (k : Nat) (cs : List (Clause (Fin m))) :=
  (List.finRange m).flatMap (fun i => checks k m i.val) ++ cs.map (emit k)

/-- Supply a separate first projection of arity k+1 to every slot.
The one remaining free variable of the block is abstracted last. -/
def program (k : Nat) (cs : List (Clause (Fin m))) : Term :=
  .lam (Overlap.block m (fun _ => first k) (row (entries k cs)))

end FrontierResearch.Copies
