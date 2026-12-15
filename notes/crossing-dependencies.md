# Checking independence from the machine and colouring

15 December 2026 · [A039](../research/approaches/A039.md) · [Proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/00c54ad9b72167fd8082034072d9eaf104b8bab3) · [Paper](../output/pdf/crossing.pdf)

The imports include other proofs. We instead followed references in the types and proof values of **all 54 new theorems** recursively. The traversal found no declaration from any module starting with `FrontierResearch.Contact` or from `FrontierResearch.Colouring`. Positive controls check the module filter on both earlier results.

This test is about actual Lean dependencies. It cannot rule out independent restatements of a machine. Inspect the [source rules](../formal/FrontierResearch/CrossingGraph.lean) and [review](../reviews/crossing.md) for the separate mathematical question. The test does not establish coverage of arbitrary terms.

After building the [formal proof](../docs/reproduction.md#sharing-both-sides) with Lean 4.33.1, run from `formal/` with the imports built.

```sh
LEAN_NUM_THREADS=1 lake env lean -j1 --stdin <<'LEAN'
import FrontierResearch.CrossingGraph
import FrontierResearch.ContactLocalExact
import FrontierResearch.Colouring
import Lean
open Lean Elab Command
set_option maxHeartbeats 3000000
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [`FrontierResearch.Crossing.live,
    `FrontierResearch.Crossing.deep,
    `FrontierResearch.Crossing.omitted,
    `FrontierResearch.Crossing.edgeMatters,
    `FrontierResearch.Crossing.accepts,
    `FrontierResearch.Crossing.copyTrail,
    `FrontierResearch.Crossing.grow,
    `FrontierResearch.Crossing.impossible,
    `FrontierResearch.Crossing.expose,
    `FrontierResearch.Crossing.reject,
    `FrontierResearch.Crossing.combine,
    `FrontierResearch.Crossing.bind,
    `FrontierResearch.Crossing.distribute,
    `FrontierResearch.Crossing.locked,
    `FrontierResearch.Crossing.free,
    `FrontierResearch.Crossing.Family.All.mapAll,
    `FrontierResearch.Crossing.Family.All.pick,
    `FrontierResearch.Crossing.build,
    `FrontierResearch.Crossing.read,
    `FrontierResearch.Crossing.Edge.swap,
    `FrontierResearch.Crossing.Edge.finish,
    `FrontierResearch.Crossing.unchanged,
    `FrontierResearch.Crossing.Edge.insert,
    `FrontierResearch.Crossing.Cut.exact,
    `FrontierResearch.Crossing.Path.exact,
    `FrontierResearch.Crossing.criterion,
    `FrontierResearch.Crossing.examplePath,
    `FrontierResearch.Crossing.instanceIff,
    `FrontierResearch.Crossing.controls,
    `FrontierResearch.Crossing.ensureKeeps,
    `FrontierResearch.Crossing.traceUse,
    `FrontierResearch.Crossing.ensureReads,
    `FrontierResearch.Crossing.findTrail,
    `FrontierResearch.Crossing.inside,
    `FrontierResearch.Crossing.localIff,
    `FrontierResearch.Crossing.recover,
    `FrontierResearch.Crossing.sendBody,
    `FrontierResearch.Crossing.discharge,
    `FrontierResearch.Crossing.sendLocal,
    `FrontierResearch.Crossing.unshift,
    `FrontierResearch.Crossing.finishPair,
    `FrontierResearch.Crossing.gather,
    `FrontierResearch.Crossing.scatter,
    `FrontierResearch.Crossing.pairLocked,
    `FrontierResearch.Crossing.insertPair,
    `FrontierResearch.Crossing.pairFree,
    `FrontierResearch.Crossing.atEndpoints,
    `FrontierResearch.Crossing.sameFold,
    `FrontierResearch.Crossing.rewire,
    `FrontierResearch.Crossing.Family.All.zip,
    `FrontierResearch.Crossing.commonScope,
    `FrontierResearch.Crossing.localScope,
    `FrontierResearch.Crossing.threshold,
    `FrontierResearch.Crossing.sharp]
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

The targeted run printed `PASS. Both controls found. Inspected 4282 declarations.` This includes library declarations.
