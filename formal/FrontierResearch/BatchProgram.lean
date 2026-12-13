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
inductive Execute (n : Nat) : List Job → Board → Prop where
  | finish : Runs s → Execute n [] s
  | var : {e : List Nat} → e[i]? = some a →
      Execute n (forward a x (blockLimit n) :: q) s →
      Execute n (run e (.var i) x d :: q) s
  | beta : Execute n (run (env e) u 0 (blockLimit n) :: run (0 :: env e) b 1 (blockLimit n) ::
        forward 1 (up x) (blockLimit n) :: push q) (liftBoard s) →
      Execute n (run e (.app (.lam b) u) x d :: q) s
  | callFn : HeadOpen f →
      Execute n (run (env e) f 2 (blockLimit n) :: run (env e) u 0 (blockLimit n) ::
        forward 1 (up x) (blockLimit n) :: push q) (post 2 (call 0 1) :: liftBoard s) →
      Execute n (run e (.app f u) x d :: q) s
  | lambda : Execute n (run (0 :: env e) b 1 (blockLimit n) :: push q)
        (post (up x) (call 0 1) :: liftBoard s) →
      Execute n (run e (.lam b) x d :: q) s
  | send : Execute n (q.map (Job.move (link x y))) (s.map (Msg.move (link x y))) →
      Execute n (forward x y d :: q) s
  | publish : Execute n (run (env e) t 0 d :: push q)
        (post (up x) (hideKey (newKey s) 0) :: (protect (newKey s) e ++ liftBoard s)) →
      Execute n (run e t x (d+1) :: q) s
  | request : Execute n (forward 2 (up y) d :: push q)
        (post (up x) (hideKey (newKey s) 0) :: probe (newKey s) n 0 ::
          replay (newKey s) 0 1 2 :: liftBoard s) →
      Execute n (forward x y (d+1) :: q) s

def initial (n : Nat) (t : Term) := run (List.range (slots t)) t (slots t) (blockLimit n)
def Accept (n : Nat) (t : Term) := Execute n [initial n t] []

end FrontierResearch.Batch
