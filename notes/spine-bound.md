# Short calls to long projections

14 December 2026 · Codex TLCA-14-spine-bound · [#239](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/239) · base [b93afdd7db0c467f3cf44d31b798779188f32baf](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/b93afdd7db0c467f3cf44d31b798779188f32baf) · proof in review

## Question

For the lists in [C092](../research/claims/C092.md) with arity s=k+1, does the graph suffice whenever every variable receives fewer than n arguments? Count a call before the projections are supplied. Erase a lambda with an unused parameter when it has an argument, and also inspect the erased argument. A large left subtree can receive few actual inputs.

## Proposed proof

Track the number of unused lambdas and the number of inputs already delivered to the head beneath them. Inspect every subtree. For n>s use the earlier upper bound. For 2≤n≤s read the first-input equations for necessity. For sufficiency use a fixed sequence of simple types whose first domain at height H≥s is the type at H−s and whose codomain has height H−1. Give each projection n−2 private parameters in positions 2 through n−1, quantified at its root. Prove that every subtree accepts further inputs up to the bound. Use the canonical domains where a call stops early. Test the boundary with a call of length n and a longer projection.

## Scope

The question concerns these application trees with unused binders and the shared projection suppliers. Arbitrary operands and used lambdas still require a separate argument.

## First result

The [exact theorem](../formal/FrontierResearch/SpineBoundExact.lean#L16) applies at every n≥2. [Counting](../formal/FrontierResearch/SpineBoundRead.lean#L8) is simpler with a parameter j. Start at zero, read the function of an application at j+1 and its argument at zero, subtract one at an unused binder with floor zero. Test j<n at every slot. At these inputs a call that needs a fixed domain takes its first argument in the sense of the original graph.

The [next opening](../formal/FrontierResearch/SpineBoundFields.lean#L62) costs the length of the fixed prefix plus two. [Stopping early](../formal/FrontierResearch/SpineBoundChoose.lean#L27) restores the simple type. [The induction](../formal/FrontierResearch/SpineBoundBuild.lean#L43) anticipates all later arguments together. It also supplies a sufficient condition for longer calls, requiring an equation at the nth and later arguments delivered to each variable. This last condition need not be necessary.

Seven Lean modules checked in dependency order with Lean 4.33.1. All 25 new axiom inventories use only the standard allowed axioms. No clean replay at this checkpoint.
