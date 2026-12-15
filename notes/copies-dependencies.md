# Proof dependencies of the reductions

15 December 2026 · [Proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/0430569642a0b045e03d62e23bb3af70541be244) · [Archive of the clean check](../results/copies-check.json)

After building from `formal/` with the pinned Lean 4.33.1, use the following query there. The imports include the contact and colouring theorems as positive controls for the detector. The roots cover every declaration under `FrontierResearch.Copies` in the four combined imports. The traversal reads the type and value of each reachable constant. The criterion concerns actual proof dependencies. It is stronger than searching those files for particular words, and it makes no claim that every imported module is absent from the build.

```sh
LEAN_NUM_THREADS=1 lake env lean -j1 --stdin <<'LEAN'
import FrontierResearch.CopiesChainChecks
import FrontierResearch.CopiesMaskChecks
import FrontierResearch.CopiesShort
import FrontierResearch.CopiesTwo
import FrontierResearch.ContactLocalExact
import FrontierResearch.Colouring
import Lean
open Lean Elab Command
set_option maxHeartbeats 12000000
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := env.constants.fold (fun ns n _ =>
    if Name.isPrefixOf `FrontierResearch.Copies n then n :: ns else ns) []
  let total := todo.length
  let moduleOf (n : Name) := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let forbidden (n : Name) :=
    match moduleOf n with
    | some m => m.toString.startsWith "FrontierResearch.Contact" ||
        m.toString.startsWith "FrontierResearch.Colour" ||
        m.toString.startsWith "FrontierResearch.Batch"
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
  logInfo m!"PASS. Both controls found. Traced {total} roots, {seen.toList.length} declarations."
LEAN
```

The targeted check returned `PASS. Both controls found. Traced 720 roots, 3871 declarations.` The roots include generated definitions, and the visited declarations include Lean library code. The exclusion covers modules whose names start with `FrontierResearch.Contact`, `FrontierResearch.Colour` or `FrontierResearch.Batch`. In particular the reductions use typing normalization, projection sharing and earlier translations, with no dependency on the auxiliary decision machine or the certificate theorem. The separate NP membership argument in the [paper](../output/pdf/copies.pdf) does use [the certificate theorem](../formal/FrontierResearch/Colouring.lean#L79).
