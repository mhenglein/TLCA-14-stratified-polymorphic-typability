# Which proofs use the auxiliary machine?

15 December 2026 · [A038](../research/approaches/A038.md) · [Proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/aa4e95192b47fb68c18833cfbc3ae1b1242cfa25) · [Paper](../output/pdf/overlay.pdf)

The seven results below share imports with earlier decision procedures. We checked the constants actually referenced by their statements and proofs. Starting at the two graph criteria, the application reduction, its separate answer, and three controls, we followed the names in the Lean types and values recursively. No visited constant was defined in a module starting with `FrontierResearch.Contact` or in `FrontierResearch.Colouring`. The two earlier theorems named in the control loop were correctly recognized in those modules.

This is a dependency check at the pinned revision. It does not exclude common lemmas on types and terms or compare all possible equivalent algorithms. The [source review](../reviews/overlay.md) addresses the mathematics. The [kernel replay](../results/overlay-formal.txt) checks proof acceptance separately.

## Run the check

Use Lean 4.33.1. After building the [proof](../docs/reproduction.md#sharing-an-input), run the following from `formal/` with the two new roots and their imports available.

```sh
LEAN_NUM_THREADS=1 lake env lean -j1 --stdin <<'LEAN'
import FrontierResearch.OverlayExamples
import FrontierResearch.OverlayFixed
import FrontierResearch.ContactLocalExact
import FrontierResearch.Colouring
import Lean
open Lean Elab Command
set_option maxHeartbeats 3000000
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [`FrontierResearch.Overlay.graph, `FrontierResearch.Overlay.walk,
    `FrontierResearch.Overlay.fixed, `FrontierResearch.Overlay.fixedApart,
    `FrontierResearch.Overlay.examplePair, `FrontierResearch.Overlay.delayLimit,
    `FrontierResearch.Overlay.controls]
  let moduleOf (n : Name) := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let forbidden (n : Name) :=
    match moduleOf n with
    | some m => m.toString.startsWith "FrontierResearch.Contact" ||
        m == `FrontierResearch.Colouring
    | none => false
  for n in [`FrontierResearch.Contact.Local.exactDecision, `FrontierResearch.colouring] do
    unless forbidden n do throwError "control missed {n}"
  repeat
    match todo with
    | [] => break
    | n :: ns =>
      todo := ns
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throwError "missing {n}"
      for k in c.getUsedConstantsAsSet do
        if !seen.contains k then todo := k :: todo
  for n in seen do
    if forbidden n then throwError "dependency {n} from {moduleOf n}"
  logInfo m!"PASS. Both controls found. Inspected {seen.toList.length} declarations."
LEAN
```

The targeted run printed `PASS. Both controls found. Inspected 4195 declarations.` The count includes Lean library declarations.
