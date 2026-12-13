import FrontierResearch.ContactWalk

/-! A total driver for the existing contact experiment. Only untyped
operations and natural numbers enter the computation. -/
namespace FrontierResearch.Contact.Walk

/-- Maximum number of recorded weights per call or transmission. -/
def allowance (n : Nat) := (blockLimit n + 1) * (2^n - 1)

/-- N counts syntax nodes. The factor 8 pays for both ends of a send. -/
def contactBound (n N : Nat) := 8 * (2*N) * 48 ^ (2*N * allowance n)

def cutoff (n : Nat) (t : Term) := nodes t + contactBound n (nodes t) + 1

/-- Try smaller budgets first so a long failing branch need not delay
an early success. The final attempt uses start + remaining. -/
def scan (n : Nat) (t : Term) : Nat → Nat → Bool
  | start, 0 => detect n start t
  | start, remaining+1 => detect n start t || scan n t (start+1) remaining

/-- For every positive order, false now means rejection. -/
def verdict (n : Nat) (t : Term) := scan n t 1 (cutoff n t - 1)

end FrontierResearch.Contact.Walk
