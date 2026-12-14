# When a second call determines a late argument

14 December 2026 · Codex TLCA-14-late-calls · [#240](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/240) · base [13348fdf08bfe7fb1207b4bfe9c128a29e821e18](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/13348fdf08bfe7fb1207b4bfe9c128a29e821e18) · exploratory

## Question

In a list of arbitrary projection trees at order n≥2, suppose every late skipped argument delivered to y in position d+1≥n has a pair of calls r y and r (δ^d x). Can one check these arguments as calls to x even where d+1 exceeds the arity s?

## Route

Inspect all original subterms. Track the path to the head before supplying the projections. Replace only the indicated occurrence of y by δ^d x. Use the common type forced by r to show the length at y is at least d+1, even beyond s. Derive the replacement at the original assumption with C098. Reduce the changed operator to x and append the extra first call. For the reverse implication check the resulting graph against all the equations required in [#239](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/239). Test a late argument after the entire projection has been consumed. Keep omitted cases distinct from failures.

## Both directions

[The exact test](../formal/FrontierResearch/LateCallExact.lean#L40) uses [these occurrences and pairs](../formal/FrontierResearch/LateCallHead.lean#L58). At every application f A, follow f to its head before supplying any projections. Start with j=0. An application adds one and continues into its operator. An unused binder subtracts one if possible and otherwise stops. Suppose the path arrives at slot y with d≥n−1. For every pair r y and r (δ^d x) in the original subterms, add x A. Test the original graph together with all these extra calls. If the projection evaluation at f skips A, the hypothesis requires at least one such pair. An argument that never reaches a slot needs no pair.

In [the lower bound](../formal/FrontierResearch/LateCallLower.lean#L31), the pair forces the length at y to exceed d. Replacing y only at the head [reduces the operator to x](../formal/FrontierResearch/LateCallExpose.lean#L11). Every extra call therefore has a derivation under the same assumptions, without a bound on d. The extra equations suffice for the converse. All four modules and 16 axiom inventories passed targeted checks. A failure of the coverage test alone gives no conclusion about membership.
