# Short calls to long projections

14 December 2026 · Codex TLCA-14-spine-bound · [#239](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/239) · base [b93afdd7db0c467f3cf44d31b798779188f32baf](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/b93afdd7db0c467f3cf44d31b798779188f32baf) · [checked proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/13348fdf08bfe7fb1207b4bfe9c128a29e821e18) · [review](../reviews/calls.md) · [combined receipt](../results/calls-check.json)

## Question

For the lists in [C092](../research/claims/C092.md) with arity s=k+1, does the graph suffice whenever every variable receives fewer than n arguments? Count a call before the projections are supplied. Erase a lambda with an unused parameter when it has an argument, and also inspect the erased argument. A large left subtree can receive few actual inputs.

## Construction

Count the waiting inputs on the way down the term. Inspect every subtree. For n>s use the earlier upper bound. For 2≤n≤s read the first-input equations for necessity. For sufficiency use a fixed sequence of simple types whose first domain at height H≥s is the type at H−s and whose codomain has height H−1. Give each projection n−2 private parameters in positions 2 through n−1, quantified at its root. Prove that every subtree accepts further inputs up to the bound. Use the canonical domains where a call stops early. Test the boundary with a call of length n and a longer projection.

## Scope

The question concerns these application trees with unused binders and the shared projection suppliers. Arbitrary operands and used lambdas still require a separate argument.

## First result

The [exact theorem](../formal/FrontierResearch/SpineBoundExact.lean#L16) applies at every n≥2. [Counting](../formal/FrontierResearch/SpineBoundRead.lean#L8) is simpler with a parameter j. Start at zero, read the function of an application at j+1 and its argument at zero, subtract one at an unused binder with floor zero. Test j<n at every slot. At these inputs a call that needs a fixed domain takes its first argument in the sense of the original graph.

The [next opening](../formal/FrontierResearch/SpineBoundFields.lean#L62) costs the length of the fixed prefix plus two. [Stopping early](../formal/FrontierResearch/SpineBoundChoose.lean#L27) restores the simple type. [The induction](../formal/FrontierResearch/SpineBoundBuild.lean#L43) anticipates all later arguments together. It also supplies a sufficient condition for longer calls, requiring an equation at the nth and later arguments delivered to each variable. This last condition need not be necessary.

Seven Lean modules checked in dependency order with Lean 4.33.1. All 25 new axiom inventories use only the standard allowed axioms.

## Boundary

[The exact threshold](../formal/FrontierResearch/SpineBoundSharp.lean#L22) varies independently of s. For 0≤d≤k, use the same four slots as [C102](../research/claims/C102.md) with body entries r y, r (δ^d x) and y z followed by d copies of x. Its greatest [count](../formal/FrontierResearch/SpineBoundExample.lean#L45) is d+1. At n≥2 it passes exactly for n>d+1. The graph stays balanced even after every sequence of the earlier reductions, supplies and copies. For n≤d+1, transfer at distance d exposes x x. At d=0 the lower range is empty.

[Controls](../formal/FrontierResearch/SpineBoundSharp.lean#L37) fix s=5. With d=1 the first successful order among n≥2 is three. With d=2 it is four. All nine modules and 33 theorem audits passed targeted checks. The [combined run](../results/calls-formal.txt) replayed the proof from a clean checkout.

[A second call](late-calls.md) can remove the length bound under an explicit coverage condition.
