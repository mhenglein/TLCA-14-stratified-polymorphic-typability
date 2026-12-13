import FrontierResearch.ContactCutoff

namespace FrontierResearch.Contact.Walk

/-- Price calls at c and sends at d. Direct beta consumes the lambda too. -/
def bill (c d : Nat) : Term → Nat
  | .var _ => d
  | .lam b => c + bill c d b
  | .app (.lam b) u => d + bill c d b + bill c d u
  | .app f u => c + d + bill c d f + bill c d u

def callMarks (n : Nat) := max 1 (2^(n-1)-1)
def sendMarks (n : Nat) := (blockLimit n+1) * (2^(n-1)-1)

def tightBound (n : Nat) (t : Term) := bill 1 8 t * 48 ^ bill (callMarks n) (sendMarks n) t
def tightCutoff (n : Nat) (t : Term) := nodes t + tightBound n t + 1

def tightVerdict (n : Nat) (t : Term) := scan n t 1 (tightCutoff n t - 1)

end FrontierResearch.Contact.Walk
