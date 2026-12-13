# TLCA 14 · Which terms are typable at each order?

[Read the main paper](output/pdf/local.pdf) · [LaTeX](paper/local.tex) · [Lean proof](formal/FrontierResearch/ContactLocalExact.lean#L46) · [Reproduce](docs/reproduction.md) · [Original question](https://tlca.di.unito.it/opltlca/opltlcasu21.html)

**Answer under the [displayed rule](research/problem.md).** For every n ≥ 2, a finite lambda term is typable exactly when one run of the [contact machine](research/claims/C034.md) reaches a safe stop. The test terminates on every open or closed input. It also works at order one under this rule. It can take a long time.

**What ordinary reduction misses.** The [new paper](output/pdf/binding.pdf) proves a limit at every n ≥ 2. Watch every beta step in every surrounding program. Keep exact normal results, every binder's use count and the positions of all repeated uses. If the label on a variable confuses even two binding distances, these observations can still agree on a typable and an untypable term. On some inputs a correct test needs [linearly many additional binding queries](research/claims/C038.md).

**[Remaining question](research/questions/Q002.md).** Can a simpler test use the exact binding links without the auxiliary machine? [The impossibility proof](research/claims/C037.md) covers a specified class of observations. It leaves this question open. Giannini and Ronchi Della Rocca already reported fixed-order inference. The [source notes](sources/README.md) explain the order-one discrepancy and the unverified journal comparison. We make no priority claim.

## The experiment

Let I = λz.z, D = λx.x x and P = λy.λz.y. Both D I and D P reduce to normal forms. At two D I passes and D P fails. D P passes at three. [Why sharing matters](output/pdf/local.pdf#page=9)

1. Give each binding an address. Inspect bodies and arguments, including those ordinary evaluation discards.
2. Track calls and copy requests. Both uses of x in D share one address. Counters limit how far requests can split.
3. Try every legal reply to the first request that can act. A quiet branch wins if call paths end and no private name has escaped its allowed depth. If all branches close, a [finite tree](formal/FrontierResearch/ContactLocalTotal.lean#L70) accounts for the failures.

## Try it

With Lean 4.33.1, Lake and Python 3.11 or later, run from the repository root.

```sh
(cd formal && lake build FrontierResearch.ContactCheck && lake env lean --run LocalCheck.lean 2 a l a 0 0 l 0)
```

This checks D I at two. Replace the last `l 0` with `l l 1` for D P. Use `a f x` for application, `l t` for abstraction and `0` for the nearest binder. [More examples](results/local-cli.txt)

Run `python3 scripts/standalone.py` to check the decision proof with Lean core. Run `python3 scripts/check_formal.py` for [all modules](formal/README.md), including both new theorems. [Clean proof receipt](results/binding-check.json) · [Fresh replay](results/binding-formal.txt) · [Measurements](experiments/records/E002.md) · [Research status](STATE.md)

## What the bound means

At order two, a contact has at most three replies. The [upper bound on search positions](research/claims/C035.md) is doubly exponential. The [examples](results/local-bench.csv) show why an interrupted search gives no verdict. The new lower bound counts input queries in a different model.

## Papers

Build either paper with `tectonic -o output/pdf paper/local.tex` or `tectonic -o output/pdf paper/binding.tex`. [Build all](docs/reproduction.md#paper) · [Archive checks](notes/archive.md)

| Paper | Editable source | PDF |
| --- | --- | --- |
| Local bounds for stratified polymorphic typability | [local.tex](paper/local.tex) | [Read](output/pdf/local.pdf) |
| What ordinary reduction misses | [binding.tex](paper/binding.tex) | [Read](output/pdf/binding.pdf) |

<details>
<summary>Earlier papers and milestones, including the independent colouring theorem</summary>

| Paper | Editable source | PDF |
| --- | --- | --- |
| Rejecting before the search | [early.tex](paper/early.tex) | [Read](output/pdf/early.pdf) |
| When to stop the contact machine | [cutoff.tex](paper/cutoff.tex) | [Read](output/pdf/cutoff.pdf) |
| One successful run suffices in stratified polymorphism | [contact.tex](paper/contact.tex) | [Read](output/pdf/contact.pdf) |
| Sharing under interruption in stratified polymorphism | [game.tex](paper/game.tex) | [Read](output/pdf/game.pdf) |
| Sharing a beta step through a projection | [sharing.tex](paper/sharing.tex) | [Read](output/pdf/sharing.pdf) |
| What can a reduction observe? | [observation.tex](paper/observation.tex) | [Read](output/pdf/observation.pdf) |
| What a self-call reveals | [operations.tex](paper/operations.tex) | [Read](output/pdf/operations.pdf) |
| What can one use cost? | [single.tex](paper/single.tex) | [Read](output/pdf/single.pdf) |
| The exact order of a shared projection | [projections.tex](paper/projections.tex) | [Read](output/pdf/projections.pdf) |
| Bounded colours and forbidden walks for stratified polymorphism | [walks.tex](paper/walks.tex) | [Read](output/pdf/walks.pdf) |
| Finite tables for stratified polymorphic typability | [tables.tex](paper/tables.tex) | [Read](output/pdf/tables.pdf) |
| Marked paths for stratified polymorphic typability | [paths.tex](paper/paths.tex) | [Read](output/pdf/paths.pdf) |

The [colouring theorem](research/claims/C007.md) is separate from this proof. The [earlier overview](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/431c6b1eb47f238a44a999e0542c768a05e0d71b/README.md) gives worked examples of the previous results.

</details>

Codex developed the proofs, checker and papers. Separate Codex readers reviewed the [decision](reviews/local.md) and [observation](reviews/binding.md) results. [Cite the exact revision](CITATION.cff) and credit the original authors separately.
