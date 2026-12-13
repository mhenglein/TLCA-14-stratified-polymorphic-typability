import FrontierResearch.ContactLocalRun

/-! Instrument the verified transitions, without preprocessing. -/
open FrontierResearch Contact Local Trial

def input : String → Option Term
  | "var" => some (.var 7)
  | "xx" => some (.app (.var 0) (.var 0))
  | "II" => some (.app i i)
  | "DI" => some (.app d i)
  | "DP2" => some (.app d (.lam (.lam (.var 1))))
  | "omega" => some (.app d d)
  | "erased" => some (.app (.lam i) (.app d d))
  | "hidden" => some (.app (.app i (.app i d)) d)
  | "fallback" => some (.app (.lam (.app (.var 1) (.var 0))) i)
  | _ => none
where
  i := Term.lam (.var 0)
  d := Term.lam (.app (.var 0) (.var 0))

structure Stats where
  outcome : String
  layers : Nat
  states : Nat
  peak : Nat

/-- States counts entire incoming layers, including the final winning
layer. The last one may short circuit. Zero budget is not a rejection. -/
def countLayers (n : Nat) : Nat → List Tagged → Nat → Nat → Nat → Stats
  | _, [], i, c, p => ⟨"no",i,c,p⟩
  | 0, _::_, i, c, p => ⟨"open",i,c,p⟩
  | k+1, x::xs, i, c, p =>
    let width := xs.length + 1
    match advance (Local.next n) (x::xs) with
    | none => ⟨"yes",i+1,c+width,max p width⟩
    | some ys => countLayers n k ys (i+1) (c+width) (max p width)

def main (args : List String) : IO Unit := do
  let [name,num,cap] := args | throw (IO.userError "case n layers")
  let some n := num.toNat? | throw (IO.userError "order")
  let some k := cap.toNat? | throw (IO.userError "test limit")
  let some t := input name | throw (IO.userError "case")
  let before ← IO.monoNanosNow
  let some s := Local.launch n t | throw (IO.userError "launch")
  let a := Local.start n s
  let st := countLayers n k [a] 0 0 0
  let after ← IO.monoNanosNow
  let e := marks n s
  let f := Walk.bill (Walk.callMarks n) (Walk.sendMarks n) t
  let old := Walk.bill 1 8 t * 48^f + 1
  let small := addressBound n t s + 1
  let bound := Walk.bill 4 10 t * 10^e + 1
  IO.println s!"{st.outcome},{st.layers},{st.states},{st.peak},{f},{e},{old},{small},{bound},{after-before}"
