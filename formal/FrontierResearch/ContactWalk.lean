import FrontierResearch.ContactWalkMove
import FrontierResearch.ContactWalkSafe

/-! A Boolean experiment on the bare input. Only the budget, the order
and the lambda term are needed. A false result is inconclusive. -/
namespace FrontierResearch.Contact.Walk

def run (n : Nat) : Nat → List Job → Board → Bool
  | 0, _, _ => false
  | k+1, q, s => ready s (k+1) && match q with
    | j :: t => match enter (early n s) (late n s) t s j with
      | none => false
      | some (r,b) => run n k r b
    | [] => match pick s with
      | none => true
      | some (m,t,u) => (actions n (early n s) t m u).any fun b => run n k [] b

def detect (n k : Nat) (t : Term) := run n k [initial t] []

end FrontierResearch.Contact.Walk
