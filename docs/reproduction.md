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

Inspect the top-level `formal`, `gate` and `infrastructure` fields and the formal log. The template status `INFRASTRUCTURE_ONLY` describes the empty experiment manifest. The separate formal field records kernel replay. No empirical experiment is used to infer completeness.

[Clean source receipt](../results/tables-check.json) · [Formal log](../results/tables-formal.txt) · [Proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/2ae21b13eda0da84ac4d7fbc2f2ef4d82c8400b9)

## Paper

With Tectonic 0.17.0, run `tectonic -o output/pdf paper/tables.tex` and `tectonic -o output/pdf paper/paths.tex`. Use `pdfinfo -url output/pdf/tables.pdf` for annotation targets. The main paper links to the table proof. The path note links to its [earlier proof revision](../results/paths-check.json). The PDF is a reading copy. The check does not require TeX.
