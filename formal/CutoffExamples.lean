import FrontierResearch.ContactCutoff

/-! The driver runs without the type system, the policy or the proof. -/
open FrontierResearch Contact Contact.Walk

def main : IO Unit := do
  let i : Term := .lam (.var 0)
  let d : Term := .lam (.app (.var 0) (.var 0))
  let ii := Term.app i i
  let tests := [
    ("order two, I I has cutoff 6 + 80 * 48^90", cutoff 2 ii == 6 + 80 * 48^90),
    ("budgets 1 through 9 are inconclusive", !scan 2 ii 1 8),
    ("budget 10 is included", scan 2 ii 1 9),
    ("final attempt alone", scan 2 ii 10 0),
    ("order one, ordinary redex", verdict 1 ii),
    ("order two, open variable in slot 7", verdict 2 (.var 7)),
    ("order two, D I", verdict 2 (.app d i))]
  for (label, ok) in tests do
    unless ok do throw (IO.userError s!"FAIL {label}")
    IO.println s!"PASS {label}"
