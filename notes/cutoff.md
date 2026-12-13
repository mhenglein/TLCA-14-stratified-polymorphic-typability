# Building the stopping rule without colouring

13 December 2026 · Codex TLCA-14-cutoff · [C028](../research/claims/C028.md) · [Proof pin](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/28df5d084b8bc3a2c48a91c0caea91caf5a2f915) · [#71](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/71) · [#73](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/73)

## What was checked

1. **Executable alone**. In an empty directory containing nine local Lean modules, the [driver](../formal/FrontierResearch/ContactCutoff.lean) built and [seven tests](../formal/CutoffExamples.lean) matched [their output](../results/cutoff-run.txt). There was no type language, typing predicate or policy in scope.
2. **Proof independently of colouring**. Add only the other 46 imports for [the theorem](../formal/FrontierResearch/ContactCutExact.lean). Rebuild and check its type, axioms and absence of graph and colouring declarations. This deliberately leaves out the structural proof, the executable structural decision and all example proofs. The import chain does use elementary shared facts about syntax, pruning, the bound on leading binders and opening. In particular [Capacity](../formal/FrontierResearch/Capacity.lean#L103) proves the block size bound without colouring.
3. **Whole repository**. [The clean replay](../results/cutoff-check.json) also checks the [adversarial examples](../formal/FrontierResearch/ContactCutTests.lean) and the [verdict controls](../formal/FrontierResearch/ContactCutControls.lean). These proofs use the projection law and the independent exclusion of Ω. No control is a premise of the stopping proof.

## Reproduce the isolation check

Use the [historical checkout](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/bc88268746d5b6e45e4e67d6828f9b998b1203bb) and Lean 4.33.1 for this exact module list. For the current tree use the [new isolation check](early.md). The following block was run with a task-specific temporary directory. It leaves the small test project in that directory for inspection. [Recorded output](../results/cutoff-isolation.txt) omits Lake's progress lines. The unknown identifiers are the expected output of successful `#check_failure` commands.

```sh
(
  set -eu
  d=$(mktemp -d "${TMPDIR:-/tmp}/TLCA-14-isolation.XXXXXXXX")
  mkdir "$d/FrontierResearch"
  cp formal/lean-toolchain formal/lakefile.toml formal/lake-manifest.json formal/CutoffExamples.lean "$d/"
  add_modules() {
    for mod in "$@"; do
      cp "formal/FrontierResearch/$mod.lean" "$d/FrontierResearch/"
    done
  }
  add_modules ContactChoice ContactCutoff ContactGame ContactProgram ContactWalk \
    ContactWalkMove ContactWalkPick ContactWalkSafe Input
  cat > "$d/Driver.lean" <<'EOF'
import FrontierResearch.ContactCutoff
#check FrontierResearch.Contact.Walk.verdict
#check_failure FrontierResearch.Ty
#check_failure FrontierResearch.Deriv
#check_failure FrontierResearch.Typable
#check_failure FrontierResearch.Contact.Policy
EOF
  (cd "$d" && lake build FrontierResearch.ContactCutoff &&
    lake env lean Driver.lean && lake env lean --run CutoffExamples.lean > observed.txt)
  diff -u results/cutoff-run.txt "$d/observed.txt"
  echo "PASS driver and seven examples, 9 local modules"
  add_modules BatchFresh BatchMachine BatchReplay BatchSound BatchValue \
    BatchWeight Blocks Capacity ContactBack ContactClock \
    ContactComplete ContactCutBoard ContactCutChain ContactCutExact ContactCutJobs \
    ContactCutLayers ContactCutMass ContactCutRepair ContactCutScan ContactExact \
    ContactFuel ContactLaunch ContactLift ContactMeet ContactNames \
    ContactRead ContactReplay ContactReserve ContactSend ContactSound \
    ContactStrong ContactTiming ContactTrace ContactWalkExact FixedFlow \
    FixedPrefix FixedSlots Normalize Prune Replace \
    Return Rigidity Scope Slots Syntax \
    Uses
  cat > "$d/Proof.lean" <<'EOF'
import FrontierResearch.ContactCutExact
open FrontierResearch Contact Walk
#check cutoffExact
#check verdictExact
#check rejection
#print axioms verdictExact
#check_failure FrontierResearch.Graph
#check_failure FrontierResearch.structural
#check_failure FrontierResearch.Check.decideOrder
EOF
  (cd "$d" && lake build FrontierResearch.ContactCutExact && lake env lean Proof.lean)
  echo "PASS isolated proof, 55 local modules"
)
```

## Practical limits

The budget is a bound on recursion depth, not on all work across the branching tree. The scan starts at one and includes its upper endpoint. For I I at order two the scan fails through nine and succeeds at ten. The numerical cutoff is 6 + 80 · 48^90. A scan with smaller upper endpoint can report only success or unknown.

In a preliminary interpreter test, a single search starting at the large bound accepted a free variable and I I. With a five-second wall-clock limit per case, D I at one and two, D P₂ at two and Ω at two gave **UNKNOWN**. Deep exploration can delay an alternative. A second test with a 36-second limit ran the capped increasing search on D I at two in 19.43 seconds, including Lean startup. The corresponding direct run at budget 53 took 2.36 seconds. These timings motivated the scan. They are observations on this Mac, outside the correctness argument.

We did not run the enormous negative cases to exhaustion. [Order-two rejection](../formal/FrontierResearch/ContactCutControls.lean#L13), [Ω](../formal/FrontierResearch/ContactCutControls.lean#L17) and [the erased loop](../formal/FrontierResearch/ContactCutControls.lean#L26) are theorems about the actual Boolean. A physical timeout or memory failure gives no answer.
