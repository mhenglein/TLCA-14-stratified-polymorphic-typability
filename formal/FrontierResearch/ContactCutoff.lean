import FrontierResearch.ContactWalk

/-! A total driver for the existing contact experiment. Only untyped
operations and natural numbers enter the computation. -/
namespace FrontierResearch.Contact.Walk

/-- Maximum number of recorded weights per call or transmission. -/
def allowance (n : Nat) := (blockLimit n + 1) * (2^n - 1)

/-- N counts syntax nodes. The factor 8 pays for both ends of a send. -/
def contactBound (n N : Nat) := 8 * (2*N) * 48 ^ (2*N * allowance n)

def cutoff (n : Nat) (t : Term) := nodes t + contactBound n (nodes t) + 1

/-- For every positive order, false now means rejection. -/
def verdict (n : Nat) (t : Term) := detect n (cutoff n t) t

end FrontierResearch.Contact.Walk
