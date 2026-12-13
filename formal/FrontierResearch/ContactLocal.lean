import FrontierResearch.ContactAddress
import FrontierResearch.ContactFirst
import FrontierResearch.ContactWalkSafe

namespace FrontierResearch.Contact.Local
open Msg Reply Walk

abbrev Tagged := List (Msg × Nat)
abbrev Demand := (Msg × Nat) × Tagged × Option Reply

def erase (s : Tagged) : Board := s.map Prod.fst
def tag (d : Nat) (s : Board) : Tagged := s.map fun m => (m,d)
def moved (s : Tagged) : Tagged := s.map fun (m,d) => (move m,d)

def find (pre : Tagged) : Tagged → Option Demand
  | [] => none
  | a :: rest =>
    match triggers (erase (pre ++ rest)) a.1 with
    | u :: _ => some (a, pre ++ rest, u)
    | [] => find (pre ++ [a]) rest

def child (j : Nat) (m : Msg) : Msg × Nat :=
  (m,match m with | replay .. => j | _ => j+1)

/-- A meet, send-call or copy-call starts with a fresh replay or call.
Their child links cross one call boundary. Token replies do not. -/
def descend (d : Nat) (news : Board) : Option Tagged :=
  match news with
  | replay .. :: _ | post _ (call ..) :: _ =>
    match d with
    | 0 => none
    | j+1 => some (news.map (child j))
  | _ => some (tag d news)

/-- Answers prepend new messages. The remaining ones are in the same
order, possibly with moved addresses. Pair them with their old caps. -/
def label (d : Nat) (rest : Tagged) (b : Board) : Option Tagged :=
  let k := b.length - rest.length
  (descend d (b.take k)).map fun front => front ++ (b.drop k).zip (rest.map Prod.snd)

def replies (n : Nat) (s : Tagged) (event : Demand) : List Tagged :=
  let ((m,d),t,u) := event
  (actions n (early n (erase s)) (erase t) m u).filterMap (label d t)

/-- None is safe silence, and some [] closes the branch. -/
def next (n : Nat) (s : Tagged) : Option (List Tagged) :=
  match find [] s with
  | none => if ready (erase s) (s.length+1) then none else some []
  | some event => some (replies n s event)

end FrontierResearch.Contact.Local
