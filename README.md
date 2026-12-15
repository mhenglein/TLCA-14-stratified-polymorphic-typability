# TLCA 14 · Which terms are typable at each order?

[Read the main paper](output/pdf/local.pdf) · [New section on shared calls](output/pdf/local.pdf#page=13) · [Editable LaTeX](paper/local.tex) · [All sources (ZIP)](output/tlca14-latex.zip) · [Lean proof](formal/FrontierResearch/ContactLocalExact.lean#L46) · [Reproduce](docs/reproduction.md) · [Original question](https://tlca.di.unito.it/opltlca/opltlcasu21.html)

**Answer under the [displayed rule](research/problem.md).** For every n ≥ 2, a finite lambda term is typable exactly when one run of the [contact machine](research/claims/C034.md) reaches a safe stop. The test terminates on every open or closed input. It also works at order one under this rule. It can take a long time.

**[How hard is the test?](output/pdf/copies.pdf)** At every fixed n ≥ 2, typability is **NP-complete**, even for closed terms. Our [translation](formal/FrontierResearch/CopiesSpectrum.lean#L8) turns each graph with at least one vertex into a term whose least order is n if three colours suffice and n+1 otherwise. Distinguishing those two answers [remains NP-hard](research/claims/C147.md) even when every maximal beta reduction reaches the identity in n+3 or n+4 steps. Lean checks both directions of the translations. The paper proves the time bounds using the [earlier certificate](research/claims/C007.md) and [external results](sources/copies.md). [LaTeX](paper/copies.tex) · [Lean](formal/FrontierResearch/CopiesThree.lean#L66) · [Review](reviews/copies.md)

**[Remaining question](research/questions/Q002.md).** Can we decide typability directly from all binding links without the machine? The full problem already survives [two identical operands](output/pdf/square.pdf), [one fixed right operand per order](output/pdf/padding.pdf) or [short reductions](output/pdf/short.pdf). A new test must handle sharing before the first contraction. On the [new conflict lists](research/claims/C146.md), polynomial-size rules using only the presence of calls and positive implications cannot always detect failure.

Giannini and Ronchi Della Rocca already reported inference at each fixed order. The [source notes](sources/README.md) explain the order-one discrepancy and the unverified journal comparison. We make no priority claim.

**[When can one move a subterm out of an application?](output/pdf/scopepath.pdf)** Follow the path to a subterm. You can always pull it out into its own binding if you go only through function positions, with at most one argument step at the end. Every other path can encode any typability question, even in a closed example. This settles [#273](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/273) for paths crossing no lambda. [LaTeX](paper/scopepath.tex) · [Lean](formal/FrontierResearch/ScopePathClass.lean#L70) · [Review](reviews/scopepath.md)

**[Sharing both sides of an application](output/pdf/crossing.pdf)** When two shared projections each take at least n arguments, only the sets of functions and arguments matter in the new graph rule. With shorter projections, swapping two pairs can change the answer. Moving a shared choice out across two calls can fail at every order. [LaTeX](paper/crossing.tex) · [Lean](formal/FrontierResearch/CrossingPair.lean#L169) · [Counterexample](formal/FrontierResearch/CrossingBoundary.lean#L11) · [Review](reviews/crossing.md)

**[When can two calls share an input?](output/pdf/overlay.pdf)** We can combine demands under binders and split calls along paths of shared projections. This gives one graph test for whole trees of calls. The unrestricted split fails even for one fixed function. Both calls always work separately with the same answer, yet sharing one input can encode any instance of the original problem. [LaTeX](paper/overlay.tex) · [Graph proof](formal/FrontierResearch/OverlayGraph.lean#L75) · [Limit](formal/FrontierResearch/OverlayFixed.lean#L49) · [Review](reviews/overlay.md)

**[When can a shared projection be inlined?](output/pdf/inline.pdf)** Suppose p returns its first input after s arguments, with 1 ≤ s < n. Each use must have a first input and can lack at most one argument. Replace each `p U` by U under s−1 fresh unused binders. Keep later arguments in place. This works under arbitrary binders. At s=n even two full calls can lose a sharing constraint. [LaTeX](paper/inline.tex) · [Lean](formal/FrontierResearch/SmallCallsGuard.lean#L131) · [Review](reviews/inline.md)

**[A direct test for local bindings](notes/joint-supply-test.md)** extends the projection lists below. A local binding can share any expression in the fragment. It compares first calls together when they have a common head or the parameter is used far enough. A [short path](notes/joint-supply-short.md) can return a different type at each call. At order two, let X and Y be binary first projections and Z a ternary one. Each call of λx.x Y on X or Z works separately. Sharing that function across both calls fails. [Exact rules](notes/joint-supply-test.md#compiling-an-entry) · [Try it](notes/joint-supply-examples.md#run-and-verify) · [Lean](formal/FrontierResearch/JointSupplyDirect.lean#L62) · [Review](reviews/joint-supply.md)

**[A direct test for different projections](output/pdf/mixed.pdf)** covers lists built from shared slots by application and unused abstraction. Each slot receives a first projection taking at least n arguments. First propagate the arities along binding links and check length equations. Then check where the arities must agree. At order two, supplying r, x, z, y with arities 2, 2, 3, 2 makes [r x, r z] pass. Adding x y makes it fail, although all lengths still agree. [LaTeX](paper/mixed.tex) · [Lean](formal/FrontierResearch/MixedCloseExact.lean#L55) · [Try the example](docs/reproduction.md#different-projection-arities) · [Review](reviews/mixed.md)

If every slot receives [the same projection](output/pdf/positions.pdf), lengths alone suffice once all comparisons have been found. Above that common arity every list passes. [LaTeX](paper/positions.tex) · [Lean](formal/FrontierResearch/TailCloseExact.lean#L35) · [Review](reviews/positions.md)

**Earlier tests.** [Short calls](output/pdf/calls.pdf) need only their first inputs. At exactly n inputs, a skipped argument can change the answer. [Counting skips](output/pdf/span.pdf) and [redirecting the last argument](output/pdf/overlap.pdf) explain how to expose such conflicts.

**[How much must a walk remember?](output/pdf/cut.pdf)** At every n ≥ 2, one redex can compare two arbitrary lists of binding links. Even the first partial substitution loses the distinction. A walk with one position, fixed finite control and no marks can follow every original link and still fail. [LaTeX](paper/cut.tex) · [Lean](formal/FrontierResearch/CutLimit.lean#L64) · [Review](reviews/cut.md)

**[Can a finite set of extra rules suffice?](output/pdf/shell.pdf)** No, if the test asks whether every reduction terminates. This covers strong beta with any finite list of unconditional rules using ordinary capture-avoiding substitution. Rules can act on lambdas. A step can even copy an argument to selected uses of its binder. The result holds for closed programs alone. [LaTeX](paper/shell.tex) · [Lean](formal/FrontierResearch/ShellClosed.lean#L100) · [Review](reviews/shell.md)

**[One fixed receiver](output/pdf/fixed.pdf)** suffices for every n ≥ 2. Even when its argument is a closed normal form, the application can express the full question. When several inputs must share a type, [no fixed number of them](research/claims/C077.md) suffices to detect failure. [LaTeX](paper/fixed.tex) · [Lean](formal/FrontierResearch/UniversalLimit.lean#L60) · [Review](reviews/fixed.md)

**[How many calls must agree?](output/pdf/together.pdf)** At every positive order a closed term with one redex can fail while every smaller selection of its passive calls passes. The first reduction removes the conflict. A [signed walk](research/claims/C073.md) decides two families exactly. For arbitrary programs it gives a [necessary test](research/claims/C072.md). [LaTeX](paper/together.tex) · [Lean](formal/FrontierResearch/ManyCallsLimit.lean#L24) · [Review](reviews/together.md)

**Direct tests so far.** We have exact answers for [nested first arguments](output/pdf/chain.pdf), [calls returning to the original binding](output/pdf/guard.pdf), [nested iterates](output/pdf/descent.pdf), [two rows of calls](output/pdf/columns.pdf) and [normal partners of the identity at two and three](output/pdf/partners.pdf). A [four-step rule](research/claims/C050.md) reduces a family of self-applications to smaller terms.

## The experiment

Let I = λz.z, D = λx.x x and P = λy.λz.y. Both D I and D P reduce to normal forms. At order two D I passes and D P fails. D P passes at three. [Why sharing matters](output/pdf/local.pdf#page=11)

1. Give each binding an address. Inspect bodies and arguments, including those ordinary evaluation discards.
2. Track calls and copy requests. Both uses of x in D share one address. Counters limit how far requests can split.
3. Try every legal reply to the first request that can act. A quiet branch wins if call paths end and no private name has escaped its allowed depth. If all branches close, a [finite tree](formal/FrontierResearch/ContactLocalTotal.lean#L70) accounts for the failures.

## Try it

With Lean 4.33.1, Lake and Python 3.11 or later, run from the repository root.

```sh
(cd formal && lake build FrontierResearch.ContactCheck && lake env lean --run LocalCheck.lean 2 a l a 0 0 l 0)
```

This checks D I at two. Replace the last `l 0` with `l l 1` for D P. Use `a f x` for application, `l t` for abstraction and `0` for the nearest binder. [More examples](results/local-cli.txt)

Run `python3 scripts/standalone.py` to check the decision proof with Lean core. Run `python3 scripts/check_formal.py` for [all modules](formal/README.md), including the [two-call proof](formal/README.md#two-shared-calls). [Clean proof receipt](results/copies-check.json) · [Fresh replay](results/copies-formal.txt) · [Measurements](experiments/records/E002.md) · [Research status](STATE.md)

## What the bound means

At order two, a contact has at most three replies. The [upper bound on search positions](research/claims/C035.md) is doubly exponential. The [examples](results/local-bench.csv) show why an interrupted search gives no verdict. The [query lower bound](research/claims/C038.md) counts input queries in a different model.

## Papers

[Download the standalone LaTeX sources](output/tlca14-latex.zip). With Python 3.11+ and Tectonic 0.17.0, run `python3 scripts/build_papers.py` at the root or inside the extracted package. Run `python3 scripts/build_papers.py --check` in the repository to compare the PDFs and ZIP byte for byte. [Build instructions](docs/reproduction.md#paper) · [Publication checks](notes/publication.md) · [Reader reports](reviews/publication.md)

| Paper | Editable source | PDF |
| --- | --- | --- |
| Local bounds for stratified polymorphic typability | [local.tex](paper/local.tex) | [Read](output/pdf/local.pdf) |
| The complexity of stratified polymorphic typability | [copies.tex](paper/copies.tex) | [Read](output/pdf/copies.pdf) |
| When can one move a subterm out of an application? | [scopepath.tex](paper/scopepath.tex) | [Read](output/pdf/scopepath.pdf) |
| Sharing both sides of an application in stratified polymorphism | [crossing.tex](paper/crossing.tex) | [Read](output/pdf/crossing.pdf) |
| When can two calls share an input? A graph test and its limit | [overlay.tex](paper/overlay.tex) | [Read](output/pdf/overlay.pdf) |
| When can a shared projection be inlined? | [inline.tex](paper/inline.tex) | [Read](output/pdf/inline.pdf) |
| When shared projections take different numbers of arguments | [mixed.tex](paper/mixed.tex) | [Read](output/pdf/mixed.pdf) |
| Following the inputs of shared projections | [positions.tex](paper/positions.tex) | [Read](output/pdf/positions.pdf) |
| How many arguments of a projection must be compared? | [calls.tex](paper/calls.tex) | [Read](output/pdf/calls.pdf) |
| When the last argument of a projection matters | [overlap.tex](paper/overlap.tex) | [Read](output/pdf/overlap.pdf) |
| Counting skipped arguments in stratified polymorphism | [span.tex](paper/span.tex) | [Read](output/pdf/span.pdf) |
| Communication across a closed argument in stratified polymorphism | [cut.tex](paper/cut.tex) | [Read](output/pdf/cut.pdf) |
| A pattern obstruction to recognizing stratified polymorphism by normalization | [shell.tex](paper/shell.tex) | [Read](output/pdf/shell.pdf) |
| A limit of normalization tests for stratified polymorphism | [rules.tex](paper/rules.tex) | [Read](output/pdf/rules.pdf) |
| One receiver for simultaneous polymorphic use | [fixed.tex](paper/fixed.tex) | [Read](output/pdf/fixed.pdf) |
| Simultaneous calls in stratified polymorphism | [together.tex](paper/together.tex) | [Read](output/pdf/together.pdf) |
| Following first arguments under self-application | [chain.tex](paper/chain.tex) | [Read](output/pdf/chain.pdf) |
| Copying arguments and following a binding through reduction | [guard.tex](paper/guard.tex) | [Read](output/pdf/guard.pdf) |
| How many arguments must move together? | [prefix.tex](paper/prefix.tex) | [Read](output/pdf/prefix.pdf) |
| Moving an unused parameter to its calls | [padding.tex](paper/padding.tex) | [Read](output/pdf/padding.pdf) |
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
