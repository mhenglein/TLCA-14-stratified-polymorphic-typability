import FrontierResearch.BatchMachine

namespace FrontierResearch.Batch
open Msg Reply

/-- The environment lists the channels of the enclosing binders first. -/
inductive Job where
  | run (env : List Nat) (term : Term) (out : Nat)
  | forward (env : List Nat) (source out fuel : Nat)

open Job

def Job.move (f : Nat → Nat) : Job → Job
  | run e t x => run (e.map f) t (f x)
  | forward e x y d => forward (e.map f) (f x) (f y) d

def link (x y z : Nat) := if z = x then y else z

/-- Reserve four channels, readdressing the entire remaining computation. -/
def push (q : List Job) := q.map (Job.move up)
def env (e : List Nat) := e.map up
def protect (i : Nat) (e : List Nat) := (env e).map (probe i 0)

def HeadOpen : Term → Prop
  | .lam _ => False
  | _ => True

/-- Execute the pending programs in order. The original program is never
annotated. Every new channel gets a fixed fresh address. At a redex put one
argument in the environment shared by all occurrences of the parameter. -/
inductive Execute (n : Nat) : List Job → Board → Prop where
  | finish : Runs s → Execute n [] s
  | var : {e : List Nat} → e[i]? = some a →
      Execute n (forward e a x (2^n) :: q) s →
      Execute n (run e (.var i) x :: q) s
  | beta : Execute n (run (env e) u 0 :: run (0 :: env e) b 1 ::
        forward (env e) 1 (up x) (2^n) :: push q) (liftBoard s) →
      Execute n (run e (.app (.lam b) u) x :: q) s
  | callFn : HeadOpen f →
      Execute n (run (env e) f 2 :: run (env e) u 0 ::
        forward (env e) 1 (up x) (2^n) :: push q) (post 2 (call 0 1) :: liftBoard s) →
      Execute n (run e (.app f u) x :: q) s
  | lambda : Execute n (run (0 :: env e) b 1 ::
        forward (env e) 2 (up x) (2^n) :: push q) (post 2 (call 0 1) :: liftBoard s) →
      Execute n (run e (.lam b) x :: q) s
  | send : Execute n (q.map (Job.move (link x y))) (s.map (Msg.move (link x y))) →
      Execute n (forward e x y d :: q) s
  | publish : Execute n (forward (env e) (up x) 0 d :: push q)
        (post (up y) (hideKey i 0) :: (protect i e ++ liftBoard s)) →
      Execute n (forward e x y (d+1) :: q) s
  | request : Execute n (forward (env e) 2 (up y) d :: push q)
        (post (up x) (hideKey i 0) :: probe i n 0 :: replay i 0 1 2 :: liftBoard s) →
      Execute n (forward e x y (d+1) :: q) s

def Accept (n : Nat) (t : Term) :=
  ∃ k, Execute n [run (List.range k) t k] []

end FrontierResearch.Batch
