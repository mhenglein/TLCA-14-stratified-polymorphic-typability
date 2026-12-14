import FrontierResearch.PairChecks
import FrontierResearch.ShellSupply
import FrontierResearch.GrowLength

namespace FrontierResearch.Span
open Term Relay Shell

/-- Leaves name the slots of the surrounding block. An extra
lambda is allowed exactly when it binds no occurrence. -/
inductive Tree (m : Nat) where
  | slot (i : Fin m)
  | later (t : Tree m)
  | join (f a : Tree m)
  deriving Repr

namespace Tree

def term (o : Nat) : Tree m → Term
  | .slot i => .var (i.val + o)
  | .later t => .lam (term (o+1) t)
  | .join f a => .app (term o f) (term o a)

/-- A call of the returned projection keeps the first argument.
Each remaining unused parameter skips exactly one argument. -/
def result (k : Nat) : Tree m → Fin m × Nat
  | .slot i => (i,0)
  | .later t => ((result k t).1,(result k t).2+1)
  | .join f a =>
    match (result k f).2 with
    | 0 => ((result k a).1,k+(result k a).2)
    | j+1 => ((result k f).1,j)

def lengthAt (k : Nat) (h : Fin m → Nat) (t : Tree m) :=
  h (t.result k).1 + (t.result k).2

/-- One equation at each use that takes its first input.
Visit both subtrees, including arguments that will be erased. -/
def Fits (k : Nat) (h : Fin m → Nat) : Tree m → Prop
  | .slot _ => True
  | .later t => Fits k h t
  | .join f a => Fits k h f ∧ Fits k h a ∧
      ((f.result k).2 = 0 → f.lengthAt k h = a.lengthAt k h + (k+1))

def filled (k : Nat) : Tree m → Term
  | .slot _ => first k
  | .later t => .lam (filled k t)
  | .join f a => .app (filled k f) (filled k a)

theorem holdAdd (i j : Nat) (t : Term) : hold i (hold j t) = hold (i+j) t := by
  induction i with
  | zero => simp [hold]
  | succ i ih => rw [Nat.succ_add,hold,hold,ih]

theorem holdClosed (k d : Nat) : (hold d (first k)).shift = hold d (first k) := by
  have e := held 0 d (single (first k))
  rw [substDelay 0 d _ (j := k) rfl] at e
  change wrap d (first k) = hold d (first k) at e
  rw [← e,shift,wrapRen _ (firstRen k)]

/-- The count describes an actual path to a delayed projection. -/
theorem evaluate (t : Tree m) (k : Nat) :
    Run (t.filled k) (hold (t.result k).2 (first k)) := by
  induction t with
  | slot => exact .refl _
  | later t ih =>
    rw [result,filled,hold]
    change Run _ (.lam (hold (t.result k).2 (first k)).shift)
    rw [holdClosed]
    exact ih.lam
  | join f a x y =>
    rw [result,filled]
    apply x.fn.trans
    cases e : (f.result k).2 with
    | zero =>
      apply y.arg.trans
      simp only [hold,← holdAdd]
      have b := Beta.root (b := delay 0 k) (u := hold (a.result k).2 (first k))
      rw [held] at b
      exact .one b
    | succ j =>
      have b := Beta.root (b := (hold j (first k)).shift) (u := a.filled k)
      rw [eraseArgument] at b
      exact .one b

end Tree
end FrontierResearch.Span
