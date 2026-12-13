import FrontierResearch.ContactWalk
import FrontierResearch.ContactFirst

/-! The schedule viewed as a transition function on untyped positions.
Absence of a demand is success. A demand with no valid answer is failure. -/
namespace FrontierResearch.Contact.Trial
open Walk

abbrev Position := List Job × Board
def start (t : Term) : Position := ([initial t],[])

def children (n : Nat) (s : Board) : List Job → Option (List Position)
  | j :: q => some (enter (early n s) (late n s) q s j).toList
  | [] =>
    match firstEvent s with
    | none => none
    | some (m,t,u) => some ((actions n (early n s) t m u).map fun b => ([],b))

def expand (n : Nat) (x : Position) : Option (List Position) :=
  if ready x.2 (x.2.length + 1) then children n x.2 x.1 else some []

/-- A depth certificate instructs the verifier to replay *all* alternatives.
Zero never certifies a loss. In particular a cutoff is not used here. -/
def check (next : α → Option (List α)) : Nat → α → Bool
  | 0, _ => false
  | k+1, x => match next x with
    | none => false
    | some ys => ys.all (check next k)

def rejects (n depth : Nat) (t : Term) := check (expand n) depth (start t)

end FrontierResearch.Contact.Trial
