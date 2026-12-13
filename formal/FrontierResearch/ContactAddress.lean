import FrontierResearch.ContactWalkMove
import FrontierResearch.ContactTight

namespace FrontierResearch.Contact.Local
open Msg Reply Walk

/-- Empty the queue before inspecting any contact. A missing slot fails. -/
def prepare (n : Nat) : Nat → List Job → Board → Option Board
  | _, [], s => some s
  | 0, _ :: _, _ => none
  | k+1, j :: q, s => match enter (early n s) (late n s) q s j with
    | none => none
    | some (r,b) => prepare n k r b

def launch (n : Nat) (t : Term) := prepare n (nodes t) [initial t] []

/-- Protect call roots. Above order one protect transmission endpoints too. -/
def refs (n : Nat) : Msg → List Nat
  | post x (call ..) => [x]
  | transmit _ x y => if n ≤ 1 then [] else [x,y]
  | _ => []

def roots (n : Nat) (s : Board) := (s.flatMap (refs n)).eraseDups

def marks (n : Nat) (s : Board) := (roots n s).length * callMarks n

def addressBound (n : Nat) (t : Term) (s : Board) := bill 1 8 t * 48 ^ marks n s

end FrontierResearch.Contact.Local
