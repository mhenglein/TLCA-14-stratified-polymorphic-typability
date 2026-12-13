# TLCA 14 · Which terms are typable at each order?

[Read the main paper](output/pdf/local.pdf) · [Editable LaTeX](paper/local.tex) · [All sources (ZIP)](output/tlca14-latex.zip) · [Lean proof](formal/FrontierResearch/ContactLocalExact.lean#L46) · [Reproduce](docs/reproduction.md) · [Original question](https://tlca.di.unito.it/opltlca/opltlcasu21.html)

**Answer under the [displayed rule](research/problem.md).** For every n ≥ 2, a finite lambda term is typable exactly when one run of the [contact machine](research/claims/C034.md) reaches a safe stop. The test terminates on every open or closed input. It also works at order one under this rule. It can take a long time.

**[What changes before a beta step](output/pdf/redirect.pdf).** A call can borrow another call’s first input when the supplied function starts with enough lambdas. This sharp rule exposes failures that the first beta step hides. We also prove two limits on using it. A direct test using all binding links [remains open](research/questions/Q002.md). [LaTeX](paper/redirect.tex) · [Lean](formal/FrontierResearch/RedirectStep.lean#L117) · [Review](reviews/redirect.md)

**[Two copies suffice](output/pdf/square.pdf).** From any term M we construct one closed normal form V. At every n ≥ 2, V V passes exactly when M does. Sharing V through D = λx.x x also requires n ≥ 3. Even the positions of the first two parameters’ uses are fixed. [LaTeX](paper/square.tex) · [Lean](formal/FrontierResearch/SquareExact.lean#L47) · [Review](reviews/square.md)

**[What a direct test must retain](output/pdf/unary.pdf).** Even if you can inspect every binding link, a fixed list of monadic second-order questions answered at every node can miss the answer. This holds through every reduction in every context. Asking which variable points to which binder recovers the input. [LaTeX](paper/unary.tex) · [Lean](formal/FrontierResearch/MonadicLimit.lean#L67) · [Review](reviews/unary.md)

**[One redex carries the whole problem](output/pdf/short.pdf).** At each n ≥ 2, we can hide any term inside one closed redex and preserve its answer at n. Every reduction to normal form returns the identity after n+3 or n+4 steps. Every proper subterm and every strict reduct passes at order one. [LaTeX](paper/short.tex) · [Lean](formal/FrontierResearch/HiddenExact.lean#L42) · [Review](reviews/short.md)

**Direct tests so far.** We have exact answers for [nested iterates](output/pdf/descent.pdf), [two rows of calls](output/pdf/columns.pdf) and [normal partners of the identity at two and three](output/pdf/partners.pdf). A [four-step rule](research/claims/C050.md) reduces a family of self-applications to smaller terms.

Giannini and Ronchi Della Rocca already reported inference at each fixed order. The [source notes](sources/README.md) explain the order-one discrepancy and the unverified journal comparison. We make no priority claim.

## The experiment

Let I = λz.z, D = λx.x x and P = λy.λz.y. Both D I and D P reduce to normal forms. At two D I passes and D P fails. D P passes at three. [Why sharing matters](output/pdf/local.pdf#page=11)

1. Give each binding an address. Inspect bodies and arguments, including those ordinary evaluation discards.
2. Track calls and copy requests. Both uses of x in D share one address. Counters limit how far requests can split.
3. Try every legal reply to the first request that can act. A quiet branch wins if call paths end and no private name has escaped its allowed depth. If all branches close, a [finite tree](formal/FrontierResearch/ContactLocalTotal.lean#L70) accounts for the failures.

## Try it

With Lean 4.33.1, Lake and Python 3.11 or later, run from the repository root.

```sh
(cd formal && lake build FrontierResearch.ContactCheck && lake env lean --run LocalCheck.lean 2 a l a 0 0 l 0)
```

This checks D I at two. Replace the last `l 0` with `l l 1` for D P. Use `a f x` for application, `l t` for abstraction and `0` for the nearest binder. [More examples](results/local-cli.txt)

Run `python3 scripts/standalone.py` to check the decision proof with Lean core. Run `python3 scripts/check_formal.py` for [all modules](formal/README.md), including the [two-call proof](formal/README.md#two-shared-calls). [Clean proof receipt](results/redirect-check.json) · [Fresh replay](results/redirect-formal.txt) · [Measurements](experiments/records/E002.md) · [Research status](STATE.md)

## What the bound means

At order two, a contact has at most three replies. The [upper bound on search positions](research/claims/C035.md) is doubly exponential. The [examples](results/local-bench.csv) show why an interrupted search gives no verdict. The [query lower bound](research/claims/C038.md) counts input queries in a different model.

## Papers

[Download the standalone LaTeX sources](output/tlca14-latex.zip). With Python 3.11+ and Tectonic 0.17.0, run `python3 scripts/build_papers.py` at the root or inside the extracted package. [Build instructions](docs/reproduction.md#paper) · [Publication checks](notes/publication.md) · [Reader reports](reviews/publication.md)

| Paper | Editable source | PDF |
| --- | --- | --- |
| Local bounds for stratified polymorphic typability | [local.tex](paper/local.tex) | [Read](output/pdf/local.pdf) |
| Moving an argument between calls in stratified polymorphism | [redirect.tex](paper/redirect.tex) | [Read](output/pdf/redirect.pdf) |
| Two copies of one normal form in stratified polymorphism | [square.tex](paper/square.tex) | [Read](output/pdf/square.pdf) |
| How many binding links must a reduction test retain? | [unary.tex](paper/unary.tex) | [Read](output/pdf/unary.pdf) |
| One redex suffices for stratified typability | [short.tex](paper/short.tex) | [Read](output/pdf/short.pdf) |
| Following the first argument in stratified self-application | [descent.tex](paper/descent.tex) | [Read](output/pdf/descent.pdf) |
| Normal partners of the identity at orders two and three | [partners.tex](paper/partners.tex) | [Read](output/pdf/partners.pdf) |
| Comparing two calls before they meet | [columns.tex](paper/columns.tex) | [Read](output/pdf/columns.pdf) |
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

Codex developed the proofs, checker and papers. Separate Codex readers reviewed the [decision](reviews/local.md), [observation](reviews/binding.md), [two-call](reviews/columns.md) and [normal partner](reviews/partners.md) results. [Cite the exact revision](CITATION.cff) and credit the original authors separately.
