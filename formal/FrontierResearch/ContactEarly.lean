import FrontierResearch.ContactTight
import FrontierResearch.ContactClash
import FrontierResearch.ContactEarlyShape

namespace FrontierResearch.Contact.Early

/-- A true answer is conclusive. A false answer only ends the preview. -/
def refute (n : Nat) : Nat → Term → Bool
  | 0, t => Clash.reject t || barrier n t
  | k+1, t => Clash.reject t || barrier n t ||
    match step t with
    | none => false
    | some u => refute n k u

/-- Inspect the input and at most one reduct before computing a power.
Always use the original input for the complete test. -/
def verdict (n : Nat) (t : Term) :=
  if refute n 1 t then false else Walk.tightVerdict n t

end FrontierResearch.Contact.Early
