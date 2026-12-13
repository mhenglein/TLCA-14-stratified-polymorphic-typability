# Do the checks see real conflicts?

13 December 2026. Codex TLCA-14-batches, A008, [issue 51](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/51). Base 308d9a46f73ebfbb64d57cfec8f1ea759f11e712. Outline.

Test the exact scenario in the first objection without a program. Key 0 lies under its own seal. Replay with a redirect carrying key 1 must allow the same identity seal and forbid a constant seal returning the free key 1. Include the same probe after crossing a different seal, a cycle reached only through a return, an inactive replay with a nontrivial redirect, and both collisions where the second merge uses a name changed by the first. Prove the inspection failures directly where possible. Distinguish these tests from source controls obtained by transporting earlier exact thresholds through the game. Use Lean and print the declarations, never infer rejection from a bounded search.

## Result

[Board checks](../formal/FrontierResearch/BatchChecks.lean#L13) separate the proposed faulty substitution from correct shadowing and capture. A copy does not overwrite any older post. The comparison of the two replies checks the new body against the old one under the new key. The first reader's proposed program therefore succeeds exactly for the old key, regardless of the different redirect. An unrelated seal cannot capture the redirected key either. These controls use the board lemma without any program typing derivation. The [source controls](../formal/FrontierResearch/BatchChecks.lean#L99) use previously proved thresholds. They give all orders, including rejected programs. These are proofs about the predicate, not measured executions of a strategy search.

In formal, `lake build FrontierResearch.BatchChecks` passed under 4.33.1. A separate test of the erased divergent argument is useful because the earlier project had proved a looping path for D D, but the absence of a successful typing does not follow from that path without an additional theorem.
