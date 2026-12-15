# Dependencies of the application path proof

15 December 2026 · [A040](../research/approaches/A040.md) · [Revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/4490713ae64e9ea410d666d9e481234004419b5a) · [Paper](../output/pdf/scopepath.pdf)

Transitive references from the types and values of all 59 new Lean theorems exclude the contact and colouring modules below. The traversal checks both positive controls. It tests proof dependencies. The mathematical claim about the path criterion also needs inspection of the [definitions](../formal/FrontierResearch/ScopePathWord.lean) and [review](../reviews/scopepath.md).

After building the [formal proof](../docs/reproduction.md#application-paths) run this from `formal/`.

```sh
LEAN_NUM_THREADS=1 lake env lean -j1 --stdin <<'LEAN'
import FrontierResearch.ScopePathClass
import FrontierResearch.ContactLocalExact
import FrontierResearch.Colouring
import Lean
open Lean Elab Command
set_option maxHeartbeats 3000000
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [`FrontierResearch.ScopePath.witnessPath,
    `FrontierResearch.ScopePath.insideYes,
    `FrontierResearch.ScopePath.pulledYes,
    `FrontierResearch.ScopePath.pulledIff,
    `FrontierResearch.ScopePath.closedOut,
    `FrontierResearch.ScopePath.family,
    `FrontierResearch.ScopePath.directTail,
    `FrontierResearch.ScopePath.splitWord,
    `FrontierResearch.ScopePath.transfer,
    `FrontierResearch.ScopePath.closedCriterion,
    `FrontierResearch.ScopePath.classification,
    `FrontierResearch.ScopePath.contextual,
    `FrontierResearch.ScopePath.boundary,
    `FrontierResearch.ScopePath.unhold,
    `FrontierResearch.ScopePath.applied,
    `FrontierResearch.ScopePath.wideClose,
    `FrontierResearch.ScopePath.wideMaker,
    `FrontierResearch.ScopePath.protect,
    `FrontierResearch.ScopePath.keepOpen,
    `FrontierResearch.ScopePath.protects,
    `FrontierResearch.ScopePath.freshMaker,
    `FrontierResearch.ScopePath.marked,
    `FrontierResearch.ScopePath.finishMark,
    `FrontierResearch.ScopePath.mark,
    `FrontierResearch.ScopePath.surroundPath,
    `FrontierResearch.ScopePath.surroundMark,
    `FrontierResearch.ScopePath.surroundType,
    `FrontierResearch.ScopePath.surroundRun,
    `FrontierResearch.ScopePath.idsPath,
    `FrontierResearch.ScopePath.idsMark,
    `FrontierResearch.ScopePath.makerShift,
    `FrontierResearch.ScopePath.receiverShift,
    `FrontierResearch.ScopePath.runIds,
    `FrontierResearch.ScopePath.dropIds,
    `FrontierResearch.ScopePath.exposeMarker,
    `FrontierResearch.ScopePath.receive,
    `FrontierResearch.ScopePath.extract,
    `FrontierResearch.ScopePath.transferBack,
    `FrontierResearch.ScopePath.clearEnv,
    `FrontierResearch.ScopePath.feedIds,
    `FrontierResearch.ScopePath.makerType,
    `FrontierResearch.ScopePath.innerType,
    `FrontierResearch.ScopePath.receiverType,
    `FrontierResearch.ScopePath.freeReceiver,
    `FrontierResearch.ScopePath.fixedReceiver,
    `FrontierResearch.ScopePath.tailClose,
    `FrontierResearch.ScopePath.tailOpen,
    `FrontierResearch.ScopePath.tailFixed,
    `FrontierResearch.ScopePath.carries,
    `FrontierResearch.ScopePath.inClose,
    `FrontierResearch.ScopePath.freshInput,
    `FrontierResearch.ScopePath.present,
    `FrontierResearch.ScopePath.absent,
    `FrontierResearch.ScopePath.noTail,
    `FrontierResearch.ScopePath.plug,
    `FrontierResearch.ScopePath.misses,
    `FrontierResearch.ScopePath.once,
    `FrontierResearch.ScopePath.toSlot,
    `FrontierResearch.ScopePath.directSafe]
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

The targeted run reported `PASS. Both controls found. Inspected 2616 declarations.` The count includes library declarations.
