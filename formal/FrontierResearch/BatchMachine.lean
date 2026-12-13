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

def up (x : Nat) := x+4
def liftBoard (s : Board) := s.map (Msg.move up)
def link (x y z : Nat) := if z = x then y else z

/-- Apply the second connection at the addresses left by the first. -/
def connect (a b c d : Nat) := link (link a c b) (link a c d) ∘ link a c

def Msg.key : Msg → Nat
  | probe i _ _ | replay i _ _ _ | post _ (token i) | post _ (hideKey i _) => i
  | post _ (call ..) => 0

def newKey (s : Board) := (s.map Msg.key).sum + 1

/-- The observer picks either a conflict and the reply to retain,
or a replay with a visible endpoint. -/
inductive Challenge : Option Reply → Msg → Board → Prop where
  | clash : post x u ∈ s → u ≠ w → Challenge (some u) (post x w) s
  | copy : (Active s x ∨ Active s y) → Challenge none (replay i x r y) s

/-- One response. P receives the address change and residual board. Only the endpoints forced by
actual deliveries, meetings or redirects may be merged. -/
inductive Answer (P : (Nat → Nat) → Board → Prop) : Option Reply → Msg → Board → Prop where
  | meet : post x (call c d) ∈ s →
      P (connect a b c d) (s.map (Msg.move (connect a b c d))) → Answer P (some (call c d)) (post x (call a b)) s
  | intercept : P (link y r) ((post x (token i) :: s).map (Msg.move (link y r))) →
      Answer P none (replay i x r y) s
  | pass : (∃ k, post x (token k) ∈ s ∨ post y (token k) ∈ s) →
      P (link y x) ((probe i 0 x :: s).map (Msg.move (link y x))) →
      Answer P none (replay i x r y) s
  | calls : (∃ a b, post x (call a b) ∈ s ∨ post y (call a b) ∈ s) →
      P up (post (up x) (call 0 1) :: post (up y) (call 2 3) ::
        replay i 0 (up r) 2 :: replay i 1 (up r) 3 :: liftBoard s) →
      Answer P none (replay i x r y) s
  | seals : (∃ k a, post x (hideKey k a) ∈ s ∨ post y (hideKey k a) ∈ s) →
      j = newKey (replay i x r y :: s) →
      P up (post (up x) (hideKey j 0) :: post (up y) (hideKey j 1) ::
        probe j 0 (up r) :: replay i 0 (up r) 1 :: liftBoard s) →
      Answer P none (replay i x r y) s
  | compare : post x (hideKey i a) ∈ s →
      P up (post 0 (token j) :: probe j 0 (up x) :: replay i (up a) 0 (up b) :: liftBoard s) →
      Answer P (some (hideKey i a)) (post x (hideKey j b)) s

/-- Every round permits all inspections. The observer controls the order,
including the choice of either orientation of a collision. -/
def Play : Nat → Board → Prop
  | 0, s => Quiet s
  | d+1, s =>
    (∀ x, Acc (Next s) x) ∧
    (∀ {i b x}, probe i b x ∈ s → ¬Leak s i b x) ∧
    ∀ {m t u}, s.Perm (m :: t) → Challenge u m t → Answer (fun _ => Play d) u m t

def Runs (s : Board) := ∃ d, Play d s

end FrontierResearch.Batch
