# Necessity of forced positions

**Outcome.** [C112](../research/claims/C112.md) proves the direct test for all these lists. [Article](../output/pdf/positions.pdf) · [Review](../reviews/positions.md) · [Clean verification](../results/positions-check.json). The dated note below records the original stage of work.

14 December 2026 · Codex TLCA-14-tail-lower · [#248](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/248) · base [26c6b96](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/26c6b96e29cad462e69bf1e8098f6400621b4e1e) · targeted proof checked

Use [the proposed test](tail-tests.md) for arbitrary lists of projection trees. The scope here is only the direction from typing at 2≤n≤k+1 to a solution of all directed comparisons. Interpret position d at type C by δ^d P having that type in the empty context. Prove preservation across leading quantifiers and the extra backward implication from position n−1. For a projection receiving X, compare the delayed projection at X to a delay k+1 longer at the arrow, by inverting the common lambdas. Check length preservation, the d=n−1 boundary and the heights of every mark. Finally extract one series per occurrence, retaining the shared slot assumptions. Elimination of these intermediate witnesses and the converse are separate obligations.

## Result

[Every typing supplies the comparisons](../formal/FrontierResearch/TailDemandRead.lean#L68) if n≤s. No hypothesis about short calls or shared pairs is used. The [intermediate series](../formal/FrontierResearch/TailDemandSeries.lean) has a length and a predicate on positions. The witness at a type C uses [actual delayed projections](../formal/FrontierResearch/TailDemandWitness.lean). Exposing d+s lambdas proves that a demand at d has room for all s inputs.

For an opening at the variable lookup the earlier transfer lemma recovers the source type of a delayed projection. The bound on the suffix supplies the extra arrow, including at d=n−1. For a generalization, reopen the binder at the original fresh atom. For an operator with a required first position, the [two inversions](../formal/FrontierResearch/TailDemandProjection.lean) take place at exactly the same fresh names, including at any intervening quantifiers. In the other direction replace the sole reference to the first parameter by the delayed projection and abstract.

Checked the four new modules in dependency order with Lean 4.33.1 and one worker. The 17 named axiom inventories contain only allowed dependencies. These checks do not establish the converse or a forced construction of the positions. Clean replay and independent review belong to integration.
