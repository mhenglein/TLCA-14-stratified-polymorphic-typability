import FrontierResearch.ContactCheck

/-! Run with lake env lean --run LocalCheck.lean 2 a l a 0 0 l 0.
Read prefix terms right-to-left. De Bruijn index 0 is the nearest binder. -/
open FrontierResearch Contact

def parseTerm (tokens : List String) : Option Term := do
  let [t] ← tokens.reverse.foldlM pushToken [] | none
  return t
where
  pushToken : List Term → String → Option (List Term)
    | t :: rest, "l" => some (.lam t :: rest)
    | f :: x :: rest, "a" => some (.app f x :: rest)
    | rest, token => token.toNat?.map fun i => .var i :: rest

def describe : Reason → String
  | .normal => "beta-normal after identity simplification"
  | .sharing => "self-application reaches a normal result within the order threshold"
  | .clash => "a forced application is impossible at every order"
  | .threshold => "the shared argument violates the order threshold"
  | .preview => "one contraction exposes a contradiction"
  | .quiet => "a contact branch reached safe silence"
  | .exhausted => "all contact branches closed"

def main (args : List String) : IO Unit := do
  let error := IO.userError "expected positive order and one prefix term. Example 2 a l a 0 0 l 0"
  let num :: tokens := args | throw error
  let some n := num.toNat? | throw error
  if n = 0 then throw error
  let some t := parseTerm tokens | throw error
  let r := explain n t
  IO.println s!"{if r.yes then "YES" else "NO"} · {describe r}"
