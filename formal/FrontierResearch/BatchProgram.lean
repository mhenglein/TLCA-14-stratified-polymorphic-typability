import FrontierResearch.BatchMachine
import FrontierResearch.Colouring -- uses only the free-variable count slots

namespace FrontierResearch.Batch
open Msg Reply

/-- Two kinds of outstanding work. Each job has its own countdown. -/
inductive Job where
  | run (env : List Nat) (term : Term) (out fuel : Nat)
  | forward (source out fuel : Nat)

open Job

def Job.move (f : Nat → Nat) : Job → Job
  | run e t x d => run (e.map f) t (f x) d
  | forward x y d => forward (f x) (f y) d

def push (q : List Job) := q.map (Job.move up)
def env (e : List Nat) := e.map up
def protect (i : Nat) (e : List Nat) := (env e).map (probe i 0)

def HeadOpen : Term → Prop
  | .lam _ => False
  | _ => True

/-- The only choices in the queue are whether to publish before entering a
closure or to request a private copy before sending. The board computes
the new key. A beta step installs the argument once for all occurrences. -/
inductive Advance (n : Nat) (P : List Job → Board → Prop) : List Job → Board → Prop where
  | var : {e : List Nat} → e[i]? = some a →
      P (forward a x (blockLimit n) :: q) s →
      Advance n P (run e (.var i) x d :: q) s
  | beta : P (run (env e) u 0 (blockLimit n) :: run (0 :: env e) b 1 (blockLimit n) ::
        forward 1 (up x) (blockLimit n) :: push q) (liftBoard s) →
      Advance n P (run e (.app (.lam b) u) x d :: q) s
  | callFn : HeadOpen f →
      P (run (env e) f 2 (blockLimit n) :: run (env e) u 0 (blockLimit n) ::
        forward 1 (up x) (blockLimit n) :: push q) (post 2 (call 0 1) :: liftBoard s) →
      Advance n P (run e (.app f u) x d :: q) s
  | lambda : P (run (0 :: env e) b 1 (blockLimit n) :: push q)
        (post (up x) (call 0 1) :: liftBoard s) →
      Advance n P (run e (.lam b) x d :: q) s
  | send : P (q.map (Job.move (link x y))) (s.map (Msg.move (link x y))) →
      Advance n P (forward x y d :: q) s
  | publish : P (run (env e) t 0 d :: push q)
        (post (up x) (hideKey (newKey s) 0) :: (protect (newKey s) e ++ liftBoard s)) →
      Advance n P (run e t x (d+1) :: q) s
  | request : P (forward 2 (up y) d :: push q)
        (post (up x) (hideKey (newKey s) 0) :: probe (newKey s) n 0 ::
          replay (newKey s) 0 1 2 :: liftBoard s) →
      Advance n P (forward x y (d+1) :: q) s

/-- The size drops on every program step, including every request
or publication. Replay later has its own existence argument. -/
def loadTerm (n : Nat) : Term → Nat
  | .var _ => blockLimit n + 2
  | .lam t => loadTerm n t + blockLimit n + 1
  | .app t u => loadTerm n t + loadTerm n u + 3 * blockLimit n + 2

def loadJob (n : Nat) : Job → Nat
  | run _ t _ d => loadTerm n t + d
  | forward _ _ d => d+1

def load (n : Nat) (q : List Job) := (q.map (loadJob n)).sum

def Service (n : Nat) (P : List Job → Board → Prop) (q : List Job) (s : Board) :=
  ∀ {j t}, q.Perm (j :: t) → Advance n P (j :: t) s

/-- While jobs are pending, the observer may either select any job
or challenge any live interaction. A reply also rewires all waiting jobs.
A zero interaction budget requires silence, even between program steps. -/
def Round (n : Nat) (P : List Job → Board → Prop) : Nat → List Job → Board → Prop
  | 0, q, s => Service n P q s ∧ Quiet s
  | d+1, q, s =>
    Service n P q s ∧ (∀ x, Acc (Next s) x) ∧
    (∀ {i b x}, probe i b x ∈ s → ¬Leak s i b x) ∧
    ∀ {m t u}, s.Perm (m :: t) → Challenge u m t →
      Answer (fun f => Round n P d (q.map (Job.move f))) u m t

/-- Only a program step resets the interaction budget. When the
program budget expires the last board still must withstand all challenges. -/
def Win (n : Nat) : Nat → List Job → Board → Prop
  | 0, q, s => q = [] ∧ Runs s
  | k+1, q, s => ∃ d, Round n (Win n k) d q s

def initial (n : Nat) (t : Term) := run (List.range (slots t)) t (slots t) (blockLimit n)
def Accept (n : Nat) (t : Term) := Win n (load n [initial n t]) [initial n t] []

end FrontierResearch.Batch
