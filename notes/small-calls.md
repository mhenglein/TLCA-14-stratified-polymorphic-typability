# Inlining a projection under arbitrary binders

14 December 2026 · [#267](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/267) · [#266](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/266) · [#111](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/111)

Fix n ≥ 2 and 1 ≤ s < n. Let Pₛ return the first of s inputs. Write δt for t under one fresh unused abstraction. Consider (λx.M) Pₛ. At each occurrence of x, count immediate applications with that occurrence at the head, stopping at a lambda, an argument boundary or the end of M. Require at least max(1,s−1). Replace x U by δ^(s−1) U, processing nested occurrences and removing the binding of x. Keep every other argument where it stands.

[Inline](../formal/FrontierResearch/SmallCallsStep.lean) uses k=s−1, follows the distinguished variable i under lambda and renames every other index by ρ. A hit consumes the first argument and j additional ones with j≤k≤j+1. One can always take j=k−1 with truncated subtraction. Further applications follow the ordinary application clause. Taking j=k when available gives the same output. A bare occurrence has no clause. The rule can also eliminate a vacuous binding.

[The exact theorem](../formal/FrontierResearch/SmallCallsExact.lean) preserves typability in either direction in every term context, including ones that bind free variables of the redex. Neither M nor its arguments need be closed, normal, or drawn from a specified list grammar. The proof uses ordinary reduction and trimmed derivations. Its criterion contains no type choice, extra machine or colouring.

1. Contract the outer redex and then the first input of each exposed copy of the projection. The rule retains all later inputs. [Forward reduction](../formal/FrontierResearch/SmallCallsStep.lean)
2. In a trimmed proof of the transformed term, retrieve each argument and the proof remaining after the ignored calls. A discarded input still has its own derivation in that environment. After deleting a vacuous binder, the body may already have been generalized. Replay elimination with detour cancellation. [Reading](../formal/FrontierResearch/SmallCallsRead.lean)
3. Restore just one selector for x. It generalizes the first input over the arrow returning that input under k independent ignored parameters. The cost is k+2. Each skipped domain costs two. The assumption contains no free type names. [Supply](../formal/FrontierResearch/SmallCallsSupply.lean)
4. At most one unused binder remains. For none, instantiate at the whole result type. For one, open the proof of the last unused abstraction, take the actual body type and recover the original domain. Restore the outer generalizations. This handles calls in other calls, even in skipped positions. [Restoration](../formal/FrontierResearch/SmallCallsRestore.lean)

[Controls](../formal/FrontierResearch/SmallCallsTests.lean) include I applied twice to any open term or arbitrarily long projection, a local and free argument under λz, full and partial P₂ calls, and a skipped Ω. Deleting Ω could turn failure into success.

This eliminates one class of redexes. It leaves partially exposed occurrences, long shared suppliers, and the general question open. At the root one may separate erased inputs using [erasing](../formal/FrontierResearch/Composition.lean). Under a shared binder it would be unsound to infer a common environment from independent checks of the arguments.
