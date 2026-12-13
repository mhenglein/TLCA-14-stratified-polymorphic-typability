# Reproduce the proof

From a clean checkout with Lean and Lake 4.33.1 and Python 3.11 or later on PATH, run

```sh
python3 scripts/check_formal.py
```

This standalone check requires only [formal](../formal) and [the checker](../scripts/check_formal.py) in their original relative locations. Lean uses its bundled libraries. The script checks the runtime, compiles, compares each named theorem's axioms against [the exact sets](../formal/audit.json) and runs leanchecker on each source module. The root import file exports the modules and adds no theorems.

For a new local clone, all infrastructure checks and a source manifest, choose a new directory outside the checkout.

```sh
run_dir=$(mktemp -d "${TMPDIR:-/tmp}/TLCA-14-check.XXXXXXXX")
TMPDIR="$run_dir" python3 scripts/reproduce.py --formal --output "$run_dir/report"
```

Inspect the top-level `formal`, `gate`, `infrastructure` and `research_experiments.status` fields and the formal log. With the formal flag all four must read `PASS`. Omitting it skips the Lean run. The separate infrastructure log covers the tests only.

[Clean source receipt](../results/walks-check.json) · [Formal log](../results/walks-formal.txt) · [Proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/2cb22ff2dad2f77ec160deb66535042070da47f9)

The proof revision has 43 infrastructure tests, one registered experiment and 194 audited declarations. The receipt records source hashes for that revision. Later paper and record changes are outside that manifest. The check uses an installed toolchain.

## Order two

Run `python3 experiments/order_two.py` with stock Python. Compare [the expected output](../results/order-two.txt) and [the proof of the nine lists](../notes/order-two.md). The registered experiment allows 180 seconds. An interruption gives no negative conclusion. The [general Lean theorem](../formal/FrontierResearch/Support.lean#L80) specifies logical walks. It neither calls this script nor relies on experiment results.

## Paper

Run `tectonic -o output/pdf paper/walks.tex` with Tectonic 0.17.0, then `pdfinfo -url output/pdf/walks.pdf` to inspect the annotation targets. The [paper](../output/pdf/walks.pdf) links to declarations at the proof revision. The formal check does not need TeX.

Earlier results have separate [path](../results/paths-check.json) and [table](../results/tables-check.json) receipts. Their source files are [paths.tex](../paper/paths.tex) and [tables.tex](../paper/tables.tex). Their experiment manifests were empty.

## Projection theorem

The current check includes [the tree theorem](../formal/FrontierResearch/Trees.lean#L129). See the [63-declaration receipt](../results/projection-check.json), [formal log](../results/projection-formal.txt) and [proof source](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/70e434cde31ab680e5a347e4d280fe9d89a83120). Run `tectonic -o output/pdf paper/projections.tex` to render the three-page [paper](../output/pdf/projections.pdf). The PDF links to the proof at that revision.
