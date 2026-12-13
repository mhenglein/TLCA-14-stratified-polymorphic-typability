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

[Clean source receipt](../results/operational-check.json) · [Formal log](../results/operational-formal.txt) · [Proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/b90cb554947d76ab4b8b5118883ae46f1a1fc120)

That revision has 44 infrastructure tests, one registered experiment, 349 exact axiom checks and 46 replayed proof modules. The later helper-coverage test, papers and ledger are outside that manifest. The toolchain was installed already. [Earlier verification](../results/walks-check.json) covers the original colouring proof before the executable decision and smaller bounds.

## Compiled controls

Run `cd formal && lake exe check-colours` from the repository root. The program exercises six graph probes, the zero-order decision, witness mismatch and the shared identity. Compare [the recorded run](../results/check-colours.txt). A first run also compiles the native executable. None of this code is imported as proof evidence. The underlying function is total in Lean. A timeout in a real run is inconclusive.

## Order two

Run `python3 experiments/order_two.py` with stock Python. Compare [the expected output](../results/order-two.txt) and [the proof of the nine lists](../notes/order-two.md). The registered experiment allows 180 seconds. An interruption gives no negative conclusion. The [general Lean theorem](../formal/FrontierResearch/Support.lean#L80) specifies logical walks. It neither calls this script nor relies on experiment results.

## Paper

With Tectonic 0.17.0 and Poppler, run

```sh
for paper in operations walks; do
  tectonic -o output/pdf "paper/$paper.tex"
  pdfinfo -url "output/pdf/$paper.pdf"
done
```

The [operational](../output/pdf/operations.pdf) and [structural](../output/pdf/walks.pdf) papers link to declarations at the proof revision. The formal check does not need TeX.

Earlier results have separate [path](../results/paths-check.json) and [table](../results/tables-check.json) receipts. Their source files are [paths.tex](../paper/paths.tex) and [tables.tex](../paper/tables.tex). Their experiment manifests were empty.

## Projection theorem

The current check includes [the tree theorem](../formal/FrontierResearch/Trees.lean#L129). See the [63-declaration receipt](../results/projection-check.json), [formal log](../results/projection-formal.txt) and [proof source](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/70e434cde31ab680e5a347e4d280fe9d89a83120). Run `tectonic -o output/pdf paper/projections.tex` to render the three-page [paper](../output/pdf/projections.pdf). The PDF links to the proof at that revision.
