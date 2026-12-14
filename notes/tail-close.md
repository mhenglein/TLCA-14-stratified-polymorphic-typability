# Direct comparison of positions on the original syntax

**Outcome.** [C112](../research/claims/C112.md) proves the direct test for all these lists. [Article](../output/pdf/positions.pdf) · [Review](../reviews/positions.md) · [Clean verification](../results/positions-check.json). The dated note below records the original stage of work.

14 December 2026 · Codex TLCA-14-tail-close · [#250](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/250) · base [54b6441](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/54b644179156bccfb4ad7e6fd7a58376a0343c42) · targeted checks passed

Starting with [the intermediate equivalence](tail-build.md), remove all choices on both sides of each comparison. Enumerate m slots followed by every occurrence in preorder, including skipped arguments. Each rule relates the low vertex at zero to the high one at gap g, for g=0,1,s. Use the reverse orientation only for the unconditional result comparison. The extra comparison at an application needs a requirement at zero of its operator. Propagate in the opposite direction only from offset n−1. Let N be the total vertex count. Allow expansion from indices at most (N−1)s. Even a last outgoing step can only reach Ns.

Reject on a nonzero signed closed walk in the activated rules. Prove the following obligations.

1. The series reading is equivalent to one assignment on these vertices satisfying all comparisons, with the original required slot starts. It must be possible to fill a disjoint range without disturbing earlier entries.
2. Every such assignment validates every reached position, including the guards, so gives a potential for the graph.
3. Conversely use [signed walks](../formal/FrontierResearch/SpanRank.lean) to obtain heights at least s. Each reached position d at v leaves at least s arrows. For each b≤d, a vertex has height smaller than h(v) by an amount in [b,b+s). This follows by induction along the propagation path. The disjoint bands b=0,s,2s,… bound d. Use a separate point for the exact starting height and take positive bands beginning at 1, s+1, … to cover a final partial band. Deduce that every needed expansion is allowed.
4. Read the heights and exactly the reached positions as series. Invoke the intermediate equivalence. At n>s use the earlier upper bound, including the case s=1. An empty forest and m=0 must cause no exception.

These checks concern only shared first projections of common arity, arbitrary application and unused abstraction inside the list. A fresh independent reconstruction, definition audit, controls and integration remain separate.

## Result and limits

[The equivalence](../formal/FrontierResearch/TailCloseExact.lean#L35) holds. [The test](../formal/FrontierResearch/TailCloseRules.lean#L57) uses only the original positions, the flags they force and the existing signed walk predicate. [Forward propagation](../formal/FrontierResearch/TailCloseSound.lean) respects any satisfying assignment. For the converse the [band argument](../formal/FrontierResearch/TailCloseBands.lean) takes the ceiling of the distance above the initial height divided by s. More than (N−1)s steps of net increase would require N+1 distinct values on N vertices. This general graph bound need not be optimal on the syntax graphs. [Even inconsistent inputs](../formal/FrontierResearch/TailCloseBound.lean#L26) can only reach vertices below N and indices at most B+s. Saturating this finite set and checking a potential along a spanning forest is an ordinary algorithm. Lean states reachability inductively and the walk test as a property. It checks the equivalence and the bounds, without implementing a Boolean evaluator.

Targeted Lean 4.33.1 on the nine TailClose modules in dependency order with one worker. Separate import with 26 named axiom inventories, all subsets of propext, Classical.choice and Quot.sound. Independent controls and review, clean replay and the final paper remain to be checked at integration.
