import FrontierResearch.Input

/-! A syntax-only obstruction for Curry typing.

`forced e t` records the terms that can be used as both a function and an
argument under the currently forced variables `e`.  `clash e t` is the
hereditary obstruction: it propagates through applications, and an
abstraction is checked once with an unknown binder.  The separate true and
false binder extensions are what let the proof transport a typing
derivation through a lambda.
-/

namespace FrontierResearch.Contact.Clash

def extend (e : Nat → Bool) (p : Bool) : Nat → Bool
  | 0 => p
  | i+1 => e i

mutual
  /-- A term available as both sides of an application. -/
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
