# Reproduce the proof

From a clean checkout with Lean and Lake 4.33.1 and Python 3.11 or later on PATH, run

```sh
python3 scripts/check_formal.py
```

This standalone check requires only [formal](../formal) and [the checker](../scripts/check_formal.py) in their original relative locations. Lean uses its bundled libraries. The script checks the runtime, compiles, compares each named theorem's axioms against [the exact sets](../formal/audit.json) and checks the replay output against each source module. It then runs leanchecker with --fresh on the aggregate and its imported constants. Both checks use the same Lean kernel.

For a new local clone, all infrastructure checks and a source manifest, choose a new directory outside the checkout.

```sh
run_dir=$(mktemp -d "${TMPDIR:-/tmp}/TLCA-14-check.XXXXXXXX")
TMPDIR="$run_dir" python3 scripts/reproduce.py --formal --output "$run_dir/report"
```

Inspect the top-level `formal`, `gate`, `infrastructure` and `research_experiments.status` fields and the formal log. With the formal flag all four must read `PASS`. Omitting it skips the Lean run. The separate infrastructure log covers the tests only.

[Early rejection receipt](../results/early-check.json) · [Kernel log](../results/early-formal.txt) · [Checked revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/4ff6a4c45e5e9846488d5876ca719ca0c8652d83)

That checkout passed 45 infrastructure tests and E001, compared 1,070 exact axiom sets, replayed 133 modules and ran the fresh kernel check. The 22 executable results are recorded separately by the [isolation script](../scripts/early_isolation.py). The release notes and final paper edits are outside the source manifest.

[Previous cutoff receipt](../results/cutoff-check.json) · [Formal log](../results/cutoff-formal.txt) · [Proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/28df5d084b8bc3a2c48a91c0caea91caf5a2f915)

That revision has 45 infrastructure tests, one registered experiment, 1,021 exact axiom checks and 122 replayed proof modules. The cutoff paper and subsequent documentation are outside that manifest. The [earlier contact experiment](../results/contact-check.json) had 952 audits. [The previous game](../results/game-check.json) had 692 audits. The [projection transformation](../results/only-check.json) had 574 audits. The [local rule](../results/relay-check.json) passed with 539 audits and the [earlier joint test](../results/joint-check.json) with 499. The [contextual receipt](../results/observation-check.json) covers the first 467 audits. The [one-use receipt](../results/step-check.json) covers 374 declarations through the one-use example. The [earlier receipt](../results/operational-check.json) covers the 349 declarations through the eta theorem. The toolchain was installed already. [Earlier verification](../results/walks-check.json) covers the original colouring proof before the executable decision and smaller bounds.

## Run the early rejection test

```sh
(cd formal && lake build FrontierResearch.ContactEarly && lake env lean --run EarlyExamples.lean)
python3 scripts/early_isolation.py
```

Compare [all 22 lines](../results/early-run.txt). The [isolated build](../notes/early.md) repeats the examples with the type language absent. It then adds the proof imports and checks that the graph and colouring declarations are absent. [Early.refute](../formal/FrontierResearch/ContactEarly.lean) returns true on a contradiction. Its false result means unknown. For a complete Boolean use Early.verdict with a positive order. True then means acceptance.

## Run the earlier terminating test

```sh
(cd formal && lake build FrontierResearch.ContactCutoff && lake env lean --run CutoffExamples.lean)
```

Compare [all seven lines](../results/cutoff-run.txt). At the linked revision the [isolation check](../notes/cutoff.md) builds the program from nine modules and the proof from 55, with no colouring files. The [negative controls](../formal/FrontierResearch/ContactCutControls.lean#L13) use exact theorems. No large negative search needs to finish during verification.

## Run the original budget experiment

```sh
(cd formal && lake build FrontierResearch.ContactWalk && lake env lean --run WalkExamples.lean)
python3 scripts/contact_example.py | diff -u results/contact-run.txt -
```

These programs are separate from the proof aggregate. The [example receipt](../results/contact-examples.json) gives the proof revision, tool versions, exact commands and matched output hashes from a separate clean checkout.

The first command checks the nine examples in [this output](../results/contact-walk.txt). [The isolated build](../notes/walk.md) also verifies the absence of definitions for types, derivations, typability and policy. Lean's executable search uses a fixed schedule. Its budget counts remaining steps and bounds each inspection. Failure below the proved cutoff is inconclusive.

The second command reproduces [a particular schedule](../notes/directrun.md) with seven choices supplied by the example and a changed final choice. [The earlier isolation check](../notes/bare.md) builds the logical policy separately. None of these numerical examples is needed to prove the [uniform result](../research/claims/C027.md).

## Compiled structural controls

Run `cd formal && lake exe check-colours` from the repository root. The program exercises six graph probes, the zero-order decision, witness mismatch and the shared identity. Compare [the recorded run](../results/check-colours.txt). A first run also compiles the native executable. None of this code is imported as proof evidence. The underlying function is total in Lean. A timeout in a real run is inconclusive.

## Order two

Run `python3 experiments/order_two.py` with stock Python. Compare [the expected output](../results/order-two.txt) and [the proof of the nine lists](../notes/order-two.md). The registered experiment allows 180 seconds. An interruption gives no negative conclusion. The [general Lean theorem](../formal/FrontierResearch/Support.lean#L80) specifies logical walks. It neither calls this script nor relies on experiment results.

## Paper

With Tectonic 0.17.0 and Poppler, run

```sh
for paper in cutoff contact game sharing observation operations single walks; do
  tectonic -o output/pdf "paper/$paper.tex"
  pdfinfo -url "output/pdf/$paper.pdf"
done
```

The [cutoff](../output/pdf/cutoff.pdf), [contact](../output/pdf/contact.pdf), [game](../output/pdf/game.pdf), [sharing](../output/pdf/sharing.pdf), [contextual](../output/pdf/observation.pdf), [operational](../output/pdf/operations.pdf), [one-use](../output/pdf/single.pdf) and [structural](../output/pdf/walks.pdf) papers link to declarations at their respective proof revisions. The formal check does not need TeX.

Earlier results have separate [path](../results/paths-check.json) and [table](../results/tables-check.json) receipts. Their source files are [paths.tex](../paper/paths.tex) and [tables.tex](../paper/tables.tex). Their experiment manifests were empty.

## Projection theorem

The current check includes [the tree theorem](../formal/FrontierResearch/Trees.lean#L129). See the [63-declaration receipt](../results/projection-check.json), [formal log](../results/projection-formal.txt) and [proof source](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/70e434cde31ab680e5a347e4d280fe9d89a83120). Run `tectonic -o output/pdf paper/projections.tex` to render the three-page [paper](../output/pdf/projections.pdf). The PDF links to the proof at that revision.
