import FrontierResearch.Syntax

/-! The operational rules. All addresses and keys are natural numbers.
No rule inspects a type, a derivation or a coloured term. -/
namespace FrontierResearch.Batch

inductive Reply where
  | call (input output : Nat)
  | hideKey (key inside : Nat)
  | token (key : Nat)
  deriving DecidableEq

inductive Msg where
  | post (channel : Nat) (reply : Reply)
  | probe (key budget channel : Nat)
  | replay (key fromPort redirect toPort : Nat)
  deriving DecidableEq

abbrev Board := List Msg
open Msg Reply

def Active (s : Board) (x : Nat) := ∃ u, post x u ∈ s

/-- An observer can inspect both sides of a call, even one under a binder. -/
inductive Next (s : Board) : Nat → Nat → Prop where
  | input : post x (call a b) ∈ s → Next s a x
  | output : post x (call a b) ∈ s → Next s b x
  | inside : post x (hideKey k a) ∈ s → Next s a x

/-- A private key reached after at least d calls, while still visible. -/
inductive Leak (s : Board) (i : Nat) : Nat → Nat → Prop where
  | hit : post x (token i) ∈ s → Leak s i 0 x
  | input : post x (call a b) ∈ s → Leak s i (d-1) a → Leak s i d x
  | output : post x (call a b) ∈ s → Leak s i (d-1) b → Leak s i d x
  | inside : post x (hideKey k a) ∈ s → i ≠ k → Leak s i d a → Leak s i d x

structure Quiet (s : Board) : Prop where
  agree : ∀ {x u v}, post x u ∈ s → post x v ∈ s → u = v
  idle : ∀ {k x r y}, replay k x r y ∈ s → ¬Active s x ∧ ¬Active s y
  stops : ∀ x, Acc (Next s) x
  safe : ∀ {i d x}, probe i d x ∈ s → ¬Leak s i d x

def Reply.move (f : Nat → Nat) : Reply → Reply
  | call a b => call (f a) (f b)
  | hideKey k a => hideKey k (f a)
  | token i => token i

def Msg.move (f : Nat → Nat) : Msg → Msg
  | post x u => post (f x) (u.move f)
  | probe k n x => probe k n (f x)
  | replay i x r y => replay i (f x) (f r) (f y)

/-- A finite reduction to a board whose inspections all terminate safely.
Channels may be fused. Keys are never relabelled by this operation. -/
inductive Runs : Board → Prop where
  | done : Quiet s → Runs s
  | move : Runs (s.map (Msg.move f)) → Runs s
  | perm : s.Perm t → Runs t → Runs s
  | intercept : Runs (post x (token i) :: s) → Runs (replay i x r r :: s)
  | pass : Runs (probe i 0 x :: s) → Runs (replay i x r x :: s)
  | calls : (∃ a b, post x (call a b) ∈ s ∨ post y (call a b) ∈ s) →
      Runs (post x (call a b) :: post y (call c d) ::
        replay i a r c :: replay i b r d :: s) →
      Runs (replay i x r y :: s)
  | seals : (∃ k a, post x (hideKey k a) ∈ s ∨ post y (hideKey k a) ∈ s) →
      i ≠ j →
      Runs (post x (hideKey j a) :: post y (hideKey j b) ::
        probe j 0 r :: replay i a r b :: s) →
      Runs (replay i x r y :: s)
  | compare : post x (hideKey i a) ∈ s →
      Runs (post z (token j) :: probe j 0 x :: replay i a z b :: s) →
      Runs (post x (hideKey j b) :: s)

def up (x : Nat) := x+4

def liftBoard (s : Board) := s.map (Msg.move up)

end FrontierResearch.Batch
