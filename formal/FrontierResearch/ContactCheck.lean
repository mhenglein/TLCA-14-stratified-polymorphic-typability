import FrontierResearch.ContactAccept
import FrontierResearch.ContactStrip
import FrontierResearch.ContactClash
import FrontierResearch.ContactLocalRun

namespace FrontierResearch.Contact

inductive Reason where
  | normal | sharing | clash | threshold | preview | quiet | exhausted
  deriving DecidableEq, Repr

def Reason.yes : Reason → Bool
  | .normal | .sharing | .quiet => true
  | _ => false

/-- Every fall-through keeps the original argument structure after the
reversible identity simplification. A reduct can only refute. -/
def classify (n : Nat) (t : Term) : Reason :=
  if Early.accept n t then
    if Early.normal t then .normal else .sharing
  else if Clash.reject t then .clash
  else if Early.barrier n t then .threshold
  else if (Early.step t).any (fun u => Clash.reject u || Early.barrier n u) then .preview
  else if Local.decideTerm n t then .quiet
  else .exhausted

def explain (n : Nat) (t : Term) := classify n (Early.strip t)
def decideTerm (n : Nat) (t : Term) := (explain n t).yes

end FrontierResearch.Contact
