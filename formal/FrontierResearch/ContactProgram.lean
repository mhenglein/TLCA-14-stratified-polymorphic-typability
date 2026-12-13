import FrontierResearch.ContactGame
import FrontierResearch.Slots

/-! Two observations of the same untyped machine. No success test uses a
type. The single-trace test checks safety only at the terminal board. -/
namespace FrontierResearch.Contact
open Msg Reply

inductive Job where
  | run (env : List Nat) (term : Term) (out : Nat)

open Job

def shift (f : Nat → Nat) : Job → Job
  | run e t x => run (e.map f) t (f x)

def env (e : List Nat) := e.map up
def push (q : List Job) := q.map (shift up)
def protect (js e : List Nat) (s : Board) := guard js 0 (env e) ++ s.map move

def HeadOpen : Term → Prop
  | .lam _ => False
  | _ => True

/-- The receiver names js are reserved at entry. The separate ks are
used only at an ordinary call site, with no traffic on those names. -/
inductive Step (js ks : List Nat) :
    Job → List Job → Board → List Job → Board → Prop where
  | var : {e : List Nat} → e[i]? = some a →
      Step js ks (run e (.var i) x) q s (push q)
        (transmit js (up a) (up x) :: protect js e s)
  | lambda : Step js ks (run e (.lam t) x) q s
      (run (0 :: env e) t 1 :: push q)
      (post (up x) (call js 0 1) :: protect js e s)
  | beta : Step js ks (run e (.app (.lam t) u) x) q s
      (run (env e) u 0 :: run (0 :: env e) t 1 :: push q)
      (transmit js 1 (up x) :: protect js e s)
  | apply : HeadOpen f → Step js ks (run e (.app f u) x) q s
      (run (env e) f 2 :: run (env e) u 0 :: push q)
      (post 2 (call ks 0 1) :: transmit js 1 (up x) ::
        (guard ks 0 [0,1] ++ protect js e s))

/-- A finite run to silence. Choose any order, even reusing name vectors.
The only explicit freshness checks are those in the rules themselves. -/
inductive Finishes (n : Nat) : List Job → Board → Prop where
  | done : Quiet s → Finishes n [] s
  | enter : q.Perm (j :: t) → Size n js → Size n ks → Step js ks j t s r b →
      Finishes n r b → Finishes n q s
  | contact : s.Perm (m :: t) → Challenge u m t → Size n ks → Answer n ks u m t b f →
      Finishes n (q.map (shift f)) b → Finishes n q s

def Service (n : Nat) (P : List Job → Board → Prop) (q : List Job) (s : Board) :=
  ∀ {j t}, q.Perm (j :: t) → New n (fun js => New n (fun ks =>
    ∃ r b, Step js ks j t s r b ∧ P r b))

/-- The opponent may run any closure or interrupt at any contact. -/
def Round (n : Nat) (P : List Job → Board → Prop) : Nat → List Job → Board → Prop
  | 0, q, s => Service n P q s ∧ Quiet s
  | d+1, q, s => Service n P q s ∧ Safe s ∧
      ∀ {m t u}, s.Perm (m :: t) → Challenge u m t →
        New n (fun ks => ∃ b f, Answer n ks u m t b f ∧ Round n P d (q.map (shift f)) b)

def Against (n : Nat) : Nat → List Job → Board → Prop
  | 0, q, s => q = [] ∧ Runs n s
  | k+1, q, s => ∃ d, Round n (Against n k) d q s

def nodes : Term → Nat
  | .var _ => 1
  | .lam t => nodes t + 1
  | .app t u => nodes t + nodes u + 1

def loadJob : Job → Nat
  | run _ t _ => nodes t

def load (q : List Job) := (q.map loadJob).sum
def initial (t : Term) := run (List.range (slots t)) t (slots t)
def May (n : Nat) (t : Term) := Finishes n [initial t] []
def Wins (n : Nat) (t : Term) := Against n (nodes t) [initial t] []

end FrontierResearch.Contact
