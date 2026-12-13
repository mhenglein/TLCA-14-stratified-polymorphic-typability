namespace FrontierResearch

inductive Term where
  | var (i : Nat)
  | lam (body : Term)
  | app (fn arg : Term)
  deriving DecidableEq

/-- Exactly the number of initial slots the term can read. -/
def slots : Term → Nat
  | .var i => i+1
  | .lam p => slots p - 1
  | .app p q => max (slots p) (slots q)

/-- Number of private keys on one call. -/
def blockLimit : Nat → Nat
  | 0 => 0
  | n+1 => 2^n

end FrontierResearch
