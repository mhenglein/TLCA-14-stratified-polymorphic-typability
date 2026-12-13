# How many inputs must move together?

13 December 2026 · [#169](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/169) · [construction base](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/6bed284cc3009bac5430dd1cdc91b7245e4e2aab) · Codex TLCA-14-width

## Route

Given positive b and n ≥ 2, take j=b−1 and k=n−1 in [the used-parameter construction](used.md). Up to the b-th input every original call to p takes I. Formalize this condition for every nested subterm. An erasure preserving a call to p cannot change its head to p from something else. Thus copying a prefix of at most b inputs still gives an erasure of the target. Any extra holes are free and all steps away from the root are excluded by normality of the two operands.

Iterate without a length bound. Prove that all remaining exits pass. Descent and contraction use the old lifting theorem. For forward distribution, the first link must disappear. The erasure therefore comes from a passing term by the broken-link control. A single transfer of b+1 inputs exposes any underlying term, including the loop.

Test all quantifiers on open terms, b=1 and n=2. Distinguish finding a witness by transferring one more input from merely appealing to an arbitrary sound predicate. Allow unrestricted choice of paths. Do not infer a lower bound on other algorithms or on extensions with joint alarms.

## Result under targeted checks

[Uniform calls](../formal/FrontierResearch/WidthSame.lean) · [Copying](../formal/FrontierResearch/WidthCopy.lean) · [Paths](../formal/FrontierResearch/WidthPath.lean) · [Strict hierarchy](../formal/FrontierResearch/WidthExact.lean)

Path allows an arbitrary finite sequence, mixing the old interventions, forward distribution, strong contraction, child descent and copying at most b consecutive inputs starting with the first. A target may have more inputs, even after the part replaced. At 2 ≤ n, every visited term on this family is either a single erasure of the start or typable. The result of every contraction, descent or forward distribution passes. Hence a sound predicate on the current term can fire somewhere exactly when it fires on an erasure. This includes joint tests but does not exclude their success.

With k=n−1, width b+1 reaches M itself. Specialize to D D. Width b cannot reach that term because it has a β step to itself, violating the exit invariant. The rejection sets by reachability of the literal loop increase strictly at every positive b, at each fixed n ≥ 2. This is a lower bound on the allowed interventions. The test for unrestricted b has no completeness proof here.

Four Lean modules compiled on Lean 4.33.1 with 26 named axiom queries. There is an explicit control at n=2 and b=1. The aggregate check, readback and fresh kernel replay belong to the integrated revision.
