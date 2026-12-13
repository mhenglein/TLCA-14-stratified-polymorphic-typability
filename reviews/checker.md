# Readback of the executable test and bounds

13 December 2026 · Independent read-only Codex reviews, summarized by the integrator. These are internal checks, without external peer review.

## Witnesses and decision

[Review 19](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/19) at [debd503](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/debd50346851884786ede0584b9bea3b99460490) found the three computed closures extensionally complete for C007. It checked reflexive, symmetric and transitive matches, descent only from matching parents, terminal jumps, positive cycles, and propagation across every test constructor. The cutoff includes exactly the guards that may reject a printed terminal. For scope d a possible failure after one unary edge implies d+1 ≤ i, hence d ≤ i already. The generic procedure can scale with the literal reference index.

The reader correctly withheld integration approval for the component alone. Its new files were outside the aggregate and axiom audit. The integration now imports OneFree, which imports Decide, and covers these declarations in [the inventory](../formal/audit.json). The [fresh receipt](../results/operational-check.json) and [log](../results/operational-formal.txt) apply to the combined proof. The [compiled controls](../results/check-colours.txt) include one accepted and one rejected colouring of the same term. A witness check and exhaustive search have different costs. Neither describes untyped execution.

## Bounds, free names and verification

[Review 24](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/24) inspected d6edd4d, 24c34a2 and 68c73c0. It checked the two child cases, the live-binder condition, the predecessor budgets and small counts. The list limits at 0, 1, 2 are 0, 1, 2. Height limits are 0, 0, 2. The constraints agree between recognition and enumeration. For free renaming the reviewer checked lookup, freshness, lifting under binders, sparse indices and the order-zero counterexample. No mathematical defect was identified.

The reviewer noted that the test for a separately named audit module did not exercise discovery of unlisted helper files. The [added regression](../tests/test_formal.py) makes a helper, omits it from the simulated replay and requires rejection. The fresh marker alone cannot establish dependency coverage. [The verifier](../scripts/check_formal.py) separately checks verbose replay output against all source modules in the proof directory and the named inventory. The aggregate runs again with --fresh from an empty environment. See [the replay note](../notes/replay.md) for the distinction from earlier checks.
