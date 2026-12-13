import FrontierResearch.ContactEarly

/-! Run the executable on bare terms. No typing or proof imports. -/
open FrontierResearch Contact

def checkTest (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL {label}")
  IO.println s!"PASS {label}"

def main : IO Unit := do
  let i : Term := .lam (.var 0)
  let d : Term := .lam (.app (.var 0) (.var 0))
  let p2 : Term := .lam (.lam (.var 1))
  let p3 : Term := .lam (.lam (.lam (.var 2)))
  let eta : Term := .lam (.lam (.app (.var 1) (.var 0)))
  let extra : Term := .lam (.lam (.lam (.lam (.app (.app (.var 3) (.var 2)) (.var 1)))))
  let trap : Term := .lam (.app (.var 0) (.lam (.app (.var 0) (.var 1))))
  let loop := Term.app d d
  let one := Term.app (.app i d) d
  let two := Term.app (.app i (.app i d)) d
  let ii := Term.app i i
  checkTest "I I at 2, original cutoff" (Walk.cutoff 2 ii == 6 + 80 * 48^90)
  checkTest "I I at 2, smaller cutoff" (Walk.tightCutoff 2 ii == 6 + 25 * 48^7)
  checkTest "D P2 at 2, smaller cutoff" (Walk.tightCutoff 2 (.app d p2) == 9 + 43 * 48^13)
  checkTest "D I at 1, smaller cutoff" (Walk.tightCutoff 1 (.app d i) == 96776)
  let negatives : List (String × Nat × Term) := [
    ("D I",1,.app d i), ("D P2",2,.app d p2), ("D P3",3,.app d p3),
    ("D eta(I)",2,.app d eta), ("two arguments, three binders",3,.app d extra),
    ("loop",2,loop), ("loop",1000,loop), ("distinct trap",1000,.app trap trap),
    ("discarded loop",1000,.app (.lam i) loop),
    ("loop under binder in open term",1000,.lam (.app (.var 8) loop)),
    ("self-call beneath another binder",2,.app (.lam (.lam (.app (.var 1) (.var 1)))) p2),
    ("one step exposes loop",1000,one)]
  for (label,n,t) in negatives do
    checkTest s!"early no at {n}, {label}" (Early.refute n 1 t && !Early.verdict n t)
  checkTest "one step needed" (!Early.refute 2 0 one)
  checkTest "one step inconclusive, two sufficient" (!Early.refute 2 1 two && Early.refute 2 2 two)
  checkTest "D I at 2, D P2 at 3 and D eta(I) at 3 pass the filter"
    (!Early.refute 2 1 (.app d i) && !Early.refute 3 1 (.app d p2) && !Early.refute 3 1 (.app d eta))
  checkTest "open x x passes the filter" (!Early.refute 2 1 (.app (.var 0) (.var 0)))
  checkTest "open variable, complete yes" (Early.verdict 2 (.var 7))
  checkTest "ordinary redex, complete yes" (Early.verdict 2 ii)
