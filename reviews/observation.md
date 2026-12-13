# Which binding links does a computation reveal?

13 December 2026 · [Issue 33](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/33). Independent internal Codex readings, summarized by the integrator. No external endorsement is implied.

## First reading without Lean

A fresh reader reconstructed the two thresholds and the purpose of each eraser from the problem and a draft. They emphasized a counterexample to a stronger reading. P₂ P₂ reduces to λb.P₂, whereas P₂ L₂ reduces to λb.L₂. These are distinct normal subterms. An observer allowed to inspect their binding links would see the difference immediately. Only the whole term remains reducible until the difference has been erased.

The [paper](../output/pdf/observation.pdf) now lists the three observations on page 1, explicitly limits full information to globally normal states and gives the independent test of the isolated projection in [Lean](../formal/FrontierResearch/Hidden.lean#L94). The reader asked for the precise locked-domain lemma for open terms and a proof that the outer guard is stable under substitution, including duplication and reduction inside the guarded pair. Pages 2 and 4 now supply those arguments. Neither the inner argument nor a lone comparison outside contexts would establish the stated conclusion.

The [mixed example](../notes/mixed.md) was added after this reading. A [separate reader](exchange.md) checked the premises, the exchange and the forward reductions of that example.

## Definition and proof audit

A separate reader checked the [TLCA display](https://tlca.di.unito.it/opltlca/opltlcasu21.html) against Ty.level and Deriv.inst. The test concerns the quantified body, counts both branches with base one and gives absence zero. This audit concerns that display only.

At [8684841](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/8684841ead7ebe74b3739a36d40463979bbf5f99) they traced closedness through renaming, simultaneous substitution and all strong steps. They confirmed the omission of unobserved leaf indices, the two directions of matching, the equality of final states, and the extension through any context expressed as substitution for free slot zero. In particular a context may bind, erase or copy a guarded term. Both equivalences in Hidden have the claimed thresholds. Lean uses k = m−1. The paper takes m = n for a separation at n. The proof of noInvariant uses k = n, hence m = n+1, which also separates. They also checked the mixed-use example.

They flagged the older receipt and missing named audits on the component branch. The integrated [proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/4eafe9e6fef47d88dbe87e34e800c3abd74d1851) supplies the imports and 467 exact audits. The integrator ran the [clean checkout](../results/observation-check.json), including 45 infrastructure tests, E001 and [fresh kernel replay of 56 proof modules](../results/observation-formal.txt). The read-only reviewers did not run a second build.

The conclusion excludes predicates invariant under Tested. Classification by a richer dynamics remains open.
