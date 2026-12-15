# Reproduce the proof

## Local decision

Use Python 3.11 or later and the [pinned toolchain](../formal/lean-toolchain). From the repository root run the following commands separately.

```sh
python3 scripts/standalone.py
(cd formal && lake build FrontierResearch.ContactCheck && lake env lean --run LocalCheck.lean 2 a l a 0 0 l 0)
(cd formal && lake build FrontierResearch.ContactLocalRun && lake env python3 ../scripts/bench.py --check)
```

- The first command builds an import-free file in a fresh directory and runs `leanchecker --fresh`. To retain the source add `--emit Local.lean` with a new filename. Check the [recorded output](../results/local-standalone.txt) and [proof map](../formal/README.md).
- The second decides D I at two. After the order use one prefix term. A number denotes a de Bruijn index starting at zero. Use `l t` for a lambda and `a f x` for an application. Substitute [these arguments](../results/local-cli.txt) for more controls.
- The third is the optional [E002 benchmark](../experiments/records/E002.md) on macOS or Linux. It checks all deterministic columns. Remove `--check` to print fresh CSV. Timings and peak resident bytes vary. The registered acceptance suite runs E001 separately.

## Complexity at fixed order

[Paper](../output/pdf/copies.pdf) · [LaTeX](../paper/copies.tex) · [Proof snapshot](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/a44a5f23a6d1b7c707b2044ce3ebfdb9e05536c7) · [Proof map](../formal/README.md#complexity-at-fixed-order) · [Review](../reviews/copies.md)

Use the pinned Lean 4.33.1. For the new reductions and controls alone, run the following at the root.

```sh
(cd formal && LEAN_NUM_THREADS=1 lake build FrontierResearch.CopiesSpectrumChecks FrontierResearch.CopiesMaskChecks FrontierResearch.CopiesTwo)
```

This targeted build omits the audit and replay. Use `LEAN_NUM_THREADS=1 python3 scripts/check_formal.py` for the full check. To reproduce the [receipt](../results/copies-check.json) at the proof snapshot, use a clean checkout and run `LEAN_NUM_THREADS=1 python3 scripts/reproduce.py --formal --output ../TLCA-14-copies-replay` with a fresh output path. The clean check passed 81 tests, E001, 3,642 exact axiom inventories and [fresh kernel replay](../results/copies-formal.txt) of 590 modules. E002 was not scheduled. Publication changes come after that snapshot.

[Dependency check](../notes/copies-dependencies.md) · [Named-variable test](../notes/copies-syntax.md) · [Build the papers](#paper) · [Standalone ZIP](../output/tlca14-latex.zip). The [external complexity results](../sources/copies.md) and time bounds are ordinary mathematics.

## Application paths

[Paper](../output/pdf/scopepath.pdf) · [Source](../paper/scopepath.tex) · [Proof snapshot](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/4490713ae64e9ea410d666d9e481234004419b5a) · [Review](../reviews/scopepath.md)

Run `LEAN_NUM_THREADS=1 python3 scripts/check_formal.py` from the root with Lean 4.33.1. For just the path proof use `(cd formal && LEAN_NUM_THREADS=1 lake build FrontierResearch.ScopePathClass)`. The latter omits the axiom comparison and kernel replay. [Dependency check](../notes/scopepath-dependencies.md) · [Order-two controls](../formal/FrontierResearch/ScopePathClass.lean#L76)

The [clean receipt](../results/scopepath-check.json) and [formal log](../results/scopepath-formal.txt) refer to the pinned proof before publication edits. Reproduce with `LEAN_NUM_THREADS=1 python3 scripts/reproduce.py --formal --output ../TLCA-14-path-replay` from a clean checkout, using a fresh output path. [Paper build](#paper) · [Standalone ZIP](../output/tlca14-latex.zip)

## Sharing both sides

[Paper](../output/pdf/crossing.pdf) · [Source](../paper/crossing.tex) · [Proof map](../formal/README.md#sharing-both-sides) · [Review](../reviews/crossing.md) · [Receipt](../results/crossing-check.json) · [Replay](../results/crossing-formal.txt) · [Dependency test](../notes/crossing-dependencies.md)

For the exact [proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/00c54ad9b72167fd8082034072d9eaf104b8bab3) use Lean and Lake 4.33.1, Python 3.11 or later and a fresh output directory.

```sh
LEAN_NUM_THREADS=1 python3 scripts/reproduce.py --formal --output ../TLCA-14-crossing-report
```

The clean check includes E001, the project axiom audit and fresh kernel replay. E002 timing is unscheduled. For the nine new modules and their dependencies alone run `(cd formal && LEAN_NUM_THREADS=1 lake build FrontierResearch.CrossingGraph)`. This shorter command omits the audit and replay.

## Sharing an input

[Paper](../output/pdf/overlay.pdf) · [Source](../paper/overlay.tex) · [Proof map](../formal/README.md#sharing-an-input) · [Review](../reviews/overlay.md) · [Receipt](../results/overlay-check.json) · [Kernel replay](../results/overlay-formal.txt)

With Python 3.11 or later and Lean and Lake 4.33.1 use a clean checkout of the [audited proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/aa4e95192b47fb68c18833cfbc3ae1b1242cfa25). Pick a fresh output directory.

```sh
LEAN_NUM_THREADS=1 python3 scripts/reproduce.py --formal --output ../TLCA-14-overlay-report
```

The two roots for the additional nine modules are `FrontierResearch.OverlayExamples` and `FrontierResearch.OverlayFixed`. Building these roots alone skips the audit and replay. The combined run includes 81 tests, four E001 cases, 3,287 audited declarations and 538 modules. The formal controls are theorems for all parameters in range. E002 timing is separate. Use the [paper build](#paper) on the publication revision to reproduce the PDF and source archive.

## Inlining a shared projection

[Paper](../output/pdf/inline.pdf) · [LaTeX](../paper/inline.tex) · [Lean statements](../formal/README.md#inlining-a-shared-projection) · [Review](../reviews/inline.md) · [Receipt](../results/inline-check.json) · [Replay](../results/inline-formal.txt)

With Python 3.11 or later and Lean and Lake 4.33.1, run from a clean checkout of the [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/6ef01eb338a848f54a35ec3885fa7646dcd9e5da). Choose a new output directory outside the checkout.

```sh
LEAN_NUM_THREADS=1 python3 scripts/reproduce.py --formal --output ../TLCA-14-inline-report
```

The clean run passed 81 tests, four E001 controls, 3,221 exact axiom checks and kernel replay across 529 modules, including a fresh replay. E002 timing was unscheduled. For just the nine new modules and their imports run `(cd formal && LEAN_NUM_THREADS=1 lake build FrontierResearch.SmallCallsGuard FrontierResearch.SmallBoundaryFull)`. This shorter command skips the audit and replay.

For the article, use the [paper build](#paper) in the checkout containing the publication. With the TeX resources cached, `python3 scripts/build_papers.py --offline --check` compares all PDFs and the archive byte for byte.

## Different projection arities

For the lists of [C118](../research/claims/C118.md), supply each name with its actual arity, at least the order. Use a name for a slot, `[t]` for an unused abstraction and `[f,t]` for an application. These two examples give `ACCEPT` and `REJECT CONFLICT`, respectively.

```sh
python3 scripts/mixed.py 2 '{"r":2,"x":2,"z":3,"y":2}' '[["r","x"],["r","z"]]'
python3 scripts/mixed.py 2 '{"r":2,"x":2,"z":3,"y":2}' '[["x","y"],["r","x"],["r","z"]]'
```

The [Python illustration](../scripts/mixed.py) has [separate tests](../tests/test_mixed.py). Lean proves the mathematical equivalence. Run `(cd formal && lake build FrontierResearch.MixedCheckExact)` to build the 32 new modules and their dependencies.

## All modules and earlier results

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

The [mixed projection receipt](../results/mixed-check.json) covers [the proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/eafd7133b06f835b0d2b8ca49f3b7c1159a634d6) through [C119](../research/claims/C119.md). A [fresh kernel](../results/mixed-formal.txt) replayed 474 modules after 2,922 exact axiom checks. All 56 tests and E001 passed. E002 timing was unscheduled. [Paper](../output/pdf/mixed.pdf) · [LaTeX](../paper/mixed.tex) · [Review](../reviews/mixed.md)

The [forced position receipt](../results/positions-check.json) covers the [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/7f417a96f122f711e0344f4d8f36844f25a6f48f) through [C113](../research/claims/C113.md). A [fresh kernel](../results/positions-formal.txt) replayed 442 modules after 2,811 exact axiom checks. All 51 tests and E001 passed. E002 timing was unscheduled. For the 24 new modules run `(cd formal && lake build FrontierResearch.TailCheckExamples)`. The [Python illustration and examples](../notes/tail-check.md) have separate tests. [Paper](../output/pdf/positions.pdf) · [LaTeX](../paper/positions.tex) · [Review](../reviews/positions.md)

The [short and long call receipt](../results/calls-check.json) covers the [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/754674f09150f8d95508ec46745671a9de9db857) through [C108](../research/claims/C108.md). A [fresh kernel](../results/calls-formal.txt) replayed 418 modules after 2,729 exact axiom checks. All 45 infrastructure tests and E001 passed. E002 timing was unscheduled. For the 18 new modules run `(cd formal && lake build FrontierResearch.SpineBoundSharp FrontierResearch.LateCallLimits)`. [Paper](../output/pdf/calls.pdf) · [LaTeX](../paper/calls.tex) · [Review](../reviews/calls.md)

The [last-input receipt](../results/overlap-check.json) covers the [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/e8ed81a8d58a8f17256a9095a18dce220eadc00d) through [C102](../research/claims/C102.md). A [fresh kernel](../results/overlap-formal.txt) replayed 400 modules after 2,654 exact axiom checks. All 45 infrastructure tests and E001 passed. E002 timing was unscheduled. For the 24 new modules run `(cd formal && lake build FrontierResearch.LastInputControls)`. [Paper](../output/pdf/overlap.pdf) · [LaTeX](../paper/overlap.tex) · [Review](../reviews/overlap.md)

The [skipped-argument receipt](../results/span-check.json) covers the [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/9cd0f901d16357f31b9a0baaa52f21554913e4c2) through [C097](../research/claims/C097.md). A [fresh kernel](../results/span-formal.txt) replayed 376 modules after 2,561 exact axiom checks. All 45 infrastructure tests and E001 passed. E002 timing was unscheduled. For the 23 new modules run `(cd formal && lake build FrontierResearch.RevealFail)`. [Paper](../output/pdf/span.pdf) · [LaTeX](../paper/span.tex) · [Review](../reviews/span.md)

The [communication receipt](../results/cut-check.json) covers the [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/9943029c65231ca75aed43e2a6556145b3aa1b12) through [C091](../research/claims/C091.md). A [fresh kernel](../results/cut-formal.txt) replayed 353 modules after 2,454 exact axiom checks. All 45 infrastructure tests and E001 passed. E002 timing was unscheduled. For the 16 new modules run `(cd formal && lake build FrontierResearch.CutGridRead)`. [Paper](../output/pdf/cut.pdf) · [LaTeX](../paper/cut.tex) · [Review](../reviews/cut.md)

The [arbitrary-root receipt](../results/shell-check.json) covers the [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/7eecfcf569dba9f4532e0c70cfcb2842cc246f37) through [C085](../research/claims/C085.md). A [fresh kernel](../results/shell-formal.txt) replayed 337 modules after 2,370 exact axiom checks. All 45 infrastructure tests and E001 passed. E002 timing was unscheduled. For the new modules run `(cd formal && lake build FrontierResearch.ShellControls)`. [Paper](../output/pdf/shell.pdf) · [LaTeX](../paper/shell.tex) · [Review](../reviews/shell.md)

The [normalization receipt](../results/rules-check.json) covers the [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/8e7969ef7c112279474a4359df20335481c4bd4b) through [C081](../research/claims/C081.md). A [fresh kernel](../results/rules-formal.txt) replayed 324 modules after 2,267 exact axiom checks. The 45 infrastructure tests and E001 passed. E002 timing was unscheduled. For the new modules run `(cd formal && lake build FrontierResearch.OpaqueControls)`. [Article](../output/pdf/rules.pdf) · [LaTeX](../paper/rules.tex) · [Review](../reviews/rules.md)

The [fixed receiver receipt](../results/fixed-check.json) covers the [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/6e2bc2cbe003c29d587b26fd941370b961f38578) through [C078](../research/claims/C078.md). A [fresh kernel](../results/fixed-formal.txt) replayed 315 modules after 2,205 exact axiom checks. The 45 infrastructure tests and E001 passed. E002 timing was unscheduled. To build the fixed receiver modules run `(cd formal && lake build FrontierResearch.UniversalLimit)`. [Article](../output/pdf/fixed.pdf) · [LaTeX](../paper/fixed.tex) · [Review](../reviews/fixed.md)

The [simultaneous calls receipt](../results/together-check.json) covers the [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/92c07dee37bc512ea8689ac77521988ed415c5a0) through [C075](../research/claims/C075.md). A [fresh kernel](../results/together-formal.txt) replayed 308 modules after 2,173 exact axiom checks. The 45 infrastructure tests and E001 passed. E002 timing was unscheduled. To build the new modules run `(cd formal && lake build FrontierResearch.InheritControls FrontierResearch.ManyCallsLimit)`. [Article](../output/pdf/together.pdf) · [LaTeX](../paper/together.tex) · [Review](../reviews/together.md)

The [first-argument receipt](../results/chain-check.json) covers [the proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/2f13b8d83ec92333599133d1a8de6d158e81d7db) through [C070](../research/claims/C070.md). The [kernel replay](../results/chain-formal.txt) covers 289 modules and 2,065 exact axiom sets. For the new arguments run `(cd formal && lake build FrontierResearch.DomainChainControls FrontierResearch.LastPathExact)`. [Paper](../output/pdf/chain.pdf) · [Source](../paper/chain.tex) · [Review](../reviews/chain.md)

The [copying and return receipt](../results/guard-check.json) covers the [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/fe1bebf331dff7fea168d04c394fc9c02b2899e2) through [C066](../research/claims/C066.md). See the [replay](../results/guard-formal.txt) for 275 modules and 1,986 named exact axiom sets. To build the two new arguments run `(cd formal && lake build FrontierResearch.TransferBoundExact FrontierResearch.RecallControls)`. [Paper](../output/pdf/guard.pdf) · [Source](../paper/guard.tex) · [Review](../reviews/guard.md)

The [copying receipt](../results/prefix-check.json) covers the [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/052364143136841b0d3430613258399897274adf) through [C062](../research/claims/C062.md). The [fresh replay](../results/prefix-formal.txt) covers 261 modules and 1,916 named exact axiom sets. One Lean worker ran the proof, all 45 infrastructure tests passed and E001 passed. E002 timing was not scheduled. Run `(cd formal && lake build FrontierResearch.SquarePathExact)` for the new chain. [Paper](../output/pdf/prefix.pdf) · [LaTeX](../paper/prefix.tex) · [Review](../reviews/prefix.md)

The [distribution receipt](../results/padding-check.json) covers the [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/9c18725566e59add98132fe8ff9630b24affc1c9) of [C056](../research/claims/C056.md) through [C058](../research/claims/C058.md). The [fresh replay](../results/padding-formal.txt) covers 244 modules and 1,815 exact axiom entries. For the new modules run `(cd formal && lake build FrontierResearch.DistributeControls FrontierResearch.ParityLimit)`. [Paper](../output/pdf/padding.pdf) · [LaTeX](../paper/padding.tex) · [Review](../reviews/padding.md)

The [transfer receipt](../results/redirect-check.json) covers the [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/702be101a1d6b849ae879ed8f298dc4bf1c37661) of [C052](../research/claims/C052.md) through [C055](../research/claims/C055.md). The [fresh replay](../results/redirect-formal.txt) covers 234 modules with 1,750 exact axiom entries. Run `(cd formal && lake build FrontierResearch.ComputedExact FrontierResearch.AdaptiveLogic)` for a targeted build. [Paper](../output/pdf/redirect.pdf) · [LaTeX](../paper/redirect.tex) · [Review](../reviews/redirect.md)

The [square receipt](../results/square-check.json) covers the [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/d85dac8aea6cbcea584f376dc1b2d3d51c00b2ce) of [C050](../research/claims/C050.md) and [C051](../research/claims/C051.md). The [fresh replay](../results/square-formal.txt) covers 218 modules with 1,632 exact axiom entries. Run `(cd formal && lake build FrontierResearch.SquareExact)` for a quicker build without a full audit or replay. [Paper](../output/pdf/square.pdf) · [LaTeX](../paper/square.tex) · [Review](../reviews/square.md)

The [unary query receipt](../results/unary-check.json) covers [the combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/88da5b7665f571cb7d112dc69a639bc2869a8c24) of [C048](../research/claims/C048.md) and [C049](../research/claims/C049.md). The [fresh kernel replay](../results/unary-formal.txt) covers 215 modules with 1,608 exact axiom entries. The shorter command `(cd formal && lake build FrontierResearch.MonadicPair)` builds this argument without the full audit or replay. [Paper](../output/pdf/unary.pdf) · [LaTeX](../paper/unary.tex) · [Review](../reviews/unary.md)

The [one-redex receipt](../results/short-check.json) covers [the combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/a6f34f1740d6c79261186f897f7abbb4a7049ada) of [C047](../research/claims/C047.md). It includes 45 tests, E001, 1,533 exact axiom lists and a [fresh kernel replay](../results/short-formal.txt) of 205 modules. The shorter command `(cd formal && lake build FrontierResearch.HiddenExact)` builds the new proof without the audit or replay. [Paper](../output/pdf/short.pdf) · [LaTeX](../paper/short.tex) · [Independent readings](../reviews/short.md)

The [descent receipt](../results/descent-check.json) covers [the combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/da500322ffd57cd92ec64dd769847148bdfec554) of [C045](../research/claims/C045.md) and [C046](../research/claims/C046.md), including 1,488 audited declarations and 200 modules in the [fresh replay](../results/descent-formal.txt). For just the new argument run `(cd formal && lake build FrontierResearch.FirstExact)`. This shorter command omits the full audit and replay. [Paper](../output/pdf/descent.pdf) · [LaTeX](../paper/descent.tex) · [Independent readings](../reviews/descent.md)

The [normal partner check](../results/partners-check.json) at [f1abd82](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/f1abd8290f706ab9980e6a16e7f4bade4948092f) adds [C043](../research/claims/C043.md) and [C044](../research/claims/C044.md). It covers 1,464 declarations in the audit and 197 modules in the [replay](../results/partners-formal.txt). Run `(cd formal && lake build FrontierResearch.ThirdExact)` to build only that argument and its controls. [Review](../reviews/partners.md)

The [revised two-call proof](../results/tails-check.json) at [00c14b4](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/00c14b4e328914a2f25596a33c5e7850f2f5e0ae) adds [C041](../research/claims/C041.md) and [C042](../research/claims/C042.md). [Fresh replay](../results/tails-formal.txt) · [Review](../reviews/tails.md). Build the new argument and controls with `(cd formal && lake build FrontierResearch.TailColumns)`. Run the full command above for the audit and replay.

The [earlier two-call receipt](../results/columns-check.json) at [3e3ec9d](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/3e3ec9dbf699495b275291c19e97e8596a11844e) and [kernel replay](../results/columns-formal.txt) cover [C039](../research/claims/C039.md) and [C040](../research/claims/C040.md). Run `(cd formal && lake build FrontierResearch.ColumnLimitSize)` to build their imports and controls only. The [check notes](../reviews/columns.md) separate the compilation, ordinary argument and reader checks.

The [binding receipt](../results/binding-check.json) at [ae4d748](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/ae4d748f4e7357f166052dbf28846bf088f17e29) and [replay](../results/binding-formal.txt) cover the full formal tree including [C037](../research/claims/C037.md) and [C038](../research/claims/C038.md). To build just the companion proof, run `(cd formal && lake build FrontierResearch.BindingLimit)`. See [the dependency and axiom notes](../notes/binding.md).

The [local decision receipt](../results/local-check.json) at [4f9147d](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/4f9147d5d69d6c7253a8fd10fe48d1594ae5757c) and [kernel log](../results/local-formal.txt) cover 45 tests, E001, 1,272 exact axiom sets and fresh replay of 171 modules. See [the verification notes](../notes/local.md).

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

Use Tectonic 0.17.0 with Python 3.11 or later. From the repository root or the extracted [source package](../output/tlca14-latex.zip) run

```sh
python3 scripts/build_papers.py
```

The [builder](../scripts/build_papers.py) compiles the [complete catalogue](../README.md#papers) one article at a time in a fresh directory. It checks the final TeX logs and writes the PDFs to `output/pdf/`. For an offline build after caching the TeX resources add `--offline`. The first build may fetch Tectonic resources. Use `python3 scripts/build_papers.py --package` to recreate the downloadable ZIP. It includes the script, build dates, license, instructions and every editable paper, with each article's definitions and bibliography in its own source. It needs no Lean files.

For only the main paper run `SOURCE_DATE_EPOCH=1797206400 TZ=UTC tectonic -o output/pdf paper/local.tex` from a checkout. [Main PDF](../output/pdf/local.pdf) · [Source](../paper/local.tex) · [Combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/4f9147d5d69d6c7253a8fd10fe48d1594ae5757c) · [Package checks](../notes/publication.md). [The update on shared calls](../output/pdf/local.pdf#page=13) uses the [integrated comparison proof](../formal/FrontierResearch/JointSupplyLength.lean#L26).

Run `python3 scripts/build_papers.py --check` in a checkout with the published outputs to compare all PDFs and the standalone ZIP byte for byte. Add `--offline` to use a cached bundle. The check builds in temporary storage and leaves the published files in place. In the extracted package, first build the PDFs and regenerate the ZIP with `--package`.

The builder sets UTC and reads `SOURCE_DATE_EPOCH` values from [the per-article dates](../paper/build-epochs.json). Existing papers retain their original publication timestamps. For a new edition, update just the affected stems with the UTC Unix time for that edition and rebuild the ZIP. A new stem without a date defaults to 14 December 2026 at 00:00 UTC. Different TeX bundles or compression libraries can change bytes. If they differ, inspect the text, renderings and links before replacing a published file.

The [cutoff](../output/pdf/cutoff.pdf), [contact](../output/pdf/contact.pdf), [game](../output/pdf/game.pdf), [sharing](../output/pdf/sharing.pdf), [contextual](../output/pdf/observation.pdf), [operational](../output/pdf/operations.pdf), [one-use](../output/pdf/single.pdf) and [structural](../output/pdf/walks.pdf) papers link to declarations at their respective proof revisions. The formal check does not need TeX.

Earlier results have separate [path](../results/paths-check.json) and [table](../results/tables-check.json) receipts. Their source files are [paths.tex](../paper/paths.tex) and [tables.tex](../paper/tables.tex). Their experiment manifests were empty.

## Projection theorem

The current check includes [the tree theorem](../formal/FrontierResearch/Trees.lean#L129). See the [63-declaration receipt](../results/projection-check.json), [formal log](../results/projection-formal.txt) and [proof source](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/70e434cde31ab680e5a347e4d280fe9d89a83120). Run `tectonic -o output/pdf paper/projections.tex` to render the [projection paper](../output/pdf/projections.pdf). The PDF links to the proof at that revision.
