import FrontierResearch.ContactWalk

/-! Executable regressions. A false bounded test is not a negative verdict. -/
open FrontierResearch Contact Contact.Walk Msg Reply

def main : IO Unit := do
  let i : Term := .lam (.var 0)
  let d : Term := .lam (.app (.var 0) (.var 0))
  let loop := [post 0 (call [1,2] 1 0)]
  let shield := [post 0 (call [1,2] 1 2),post 2 (token 1),probe 1 0 0]
  let leak := [post 0 (call [1,2] 1 2),post 2 (token 0),probe 0 1 0]
  let blocked := [post 0 star, post 0 (token 9)]
  let tests := [
    ("cycle blocks silence", !ready loop 4),
    ("private token stays hidden", ready shield 4),
    ("visible token exceeds budget", !ready leak 4),
    ("incompatible posts block silence", !Walk.run 2 4 [] blocked),
    ("equal posts agree", Walk.run 2 4 [] [post 0 star, post 0 star]),
    ("open variable with a skipped slot", detect 2 2 (.var 1)),
    ("I I at order 2, budget 9 inconclusive", !detect 2 9 (.app i i)),
    ("I I at order 2, budget 10 accepts", detect 2 10 (.app i i)),
    ("D I at order 2, budget 53 accepts", detect 2 53 (.app d i))]
  for (label, ok) in tests do
    unless ok do throw (IO.userError s!"FAIL {label}")
    IO.println s!"PASS {label}"
