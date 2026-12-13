import FrontierResearch.Input

/-! A syntax-only obstruction for Curry typing.

A true mark means every possible result type passes the truth test
under compatible assignments. A false mark carries no information.
A forced operator and a forced operand cannot be applied to each other.
For an ordinary check under a lambda the new binder is unknown.
To force the lambda, try marking its binder true and look for a clash.
-/

namespace FrontierResearch.Contact.Clash

def extend (e : Nat → Bool) (p : Bool) : Nat → Bool
  | 0 => p
  | i+1 => e i

mutual
  /-- A term whose result must pass the test. -/
  def forced (e : Nat → Bool) : Term → Bool
    | .var i => e i
    | .lam body => clash (extend e true) body
    | .app _ _ => false

  /-- A hereditary syntax-only clash. -/
  def clash (e : Nat → Bool) : Term → Bool
    | .var _ => false
    | .lam body => clash (extend e false) body
    | .app fn arg => clash e fn || clash e arg || (forced e fn && forced e arg)
end

/-- Reject exactly the clash obtained with no initially forced variables. -/
def reject (t : Term) : Bool := clash (fun _ => false) t

end FrontierResearch.Contact.Clash
