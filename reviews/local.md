# Review of the local decision

13 December 2026 · [Problem](../research/problem.md) · [Revised paper](../output/pdf/local.pdf) · [Lean revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/4f9147d5d69d6c7253a8fd10fe48d1594ae5757c)

Three independent Codex readers worked read-only. Their reports are summarized here by the integrator. These are internal checks. They do not establish external endorsement or priority.

## Fresh reconstruction before Lean

[Reader 99](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/99) started with the [original question](https://tlca.di.unito.it/opltlca/opltlcasu21.html) and [paper draft](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/bb0cd29fb3c1f04f2fadf0dde5c2bd9622cbf01e/paper/local.tex). The first reconstruction preceded reading the Lean files or previous reviews.

The test launches syntax jobs, then tries all finite replies to a selected contact. Counters keep this finite. Read a quiet successful board backwards for soundness. For completeness trim the derivation, bound a prefix of used names by 2^(n−1), compress once after launch and preserve at least one fitting reply per contact. The machine receives no proof-side valuation. The reader found no counterexample to the transitions or common cut. They assessed it as an exact operational criterion, with no canonical syntax classification implied.

**Objection about failed setup.** The initial [loss equivalence](../formal/FrontierResearch/ContactLocalExact.lean#L49) had a premise that launch returned a particular board. A missing slot or exhausted queue budget could otherwise reject before a loss tree existed.

**Resolution.** [The additional proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/3c23711e6135ed90a3f3e270f0b149ac2a6960e8) maintains sufficient slots in every queued job and strictly decreases the sum of syntax sizes. [Launch succeeds](../formal/FrontierResearch/ContactLocalTotal.lean#L66) for every term and natural order. No typability premise is used. The reader rechecked the new module and accepted [both implications](../formal/FrontierResearch/ContactLocalTotal.lean#L70), including the [natural-number certificate](../formal/FrontierResearch/ContactLocalTotal.lean#L79). The existential names the computed board. Every negative input has one. A [malformed queue](../formal/FrontierResearch/ContactLocalTotal.lean#L84) still witnesses the original error case.

The revised paper also distinguishes the extension at one, gives the ordinary I I typing and monotonicity, separates the 1991 evidence from the unavailable journal text, marks the timed D D case unknown, and restates the proof-only role of the cut. The old paper pin predated the integrated audit. All code links now point to the same combined source.

## Independent rule and dependency reading

[Reader 97](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/97) compared the TLCA display with the [code snapshot](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/ba241746f4401b28eaea5d1a199bece46e1b4625), including the standalone route, independently of the first reader. The reader found no counterexample for n ≥ 2.

- [The level recursion](../formal/FrontierResearch/Syntax.lean#L56) preserves absence at zero, counts either arrow branch and shifts the index at a binder. This respects shadowing. [Instantiation](../formal/FrontierResearch/Syntax.lean#L66) checks the quantified body before replacement. The replacement can have free atoms and no dangling references. Vacuous binders are permitted. The term context covers open slots.
- The positive-order hypothesis matters when a star supplies any type. I I passes even at zero, while D I normalizes but needs two. The erased loop is tested. The review covers the displayed rule. It cannot resolve the unavailable 1994 text.
- [Search](../formal/FrontierResearch/ContactLocalRun.lean#L40) has no truncation. A loss needs all children. [One fitting reply](../formal/FrontierResearch/ContactLocalExact.lean#L9) suffices to contradict it. The reader requested clarity on arbitrary redirect maps. Pages 2 and 3 now specify that only listed keys are read, with arbitrary natural targets, and that the shift acts on these targets. A visible token after h calls violates a probe exactly when h ≥ d. A shallower occurrence is allowed.

## Independent cost and measurement reading

[Reader 100](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/100) checked [costs](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/c33e419ad28b1fb6531d621bed68df32ed82ef75), [measurements](../results/local-bench.csv) and page 10. They checked the two inequalities in N, scaling, three successors at order two and the geometric count including the final layer. For D I at two they recovered F=12, E=8 and H=5,800,000,001. For x x they recovered F=7, E=5 and H=3,400,001. Results for the two orders of D I and unfinished D D agree with the data.

They challenged the scope of the time estimate, the stronger claim about key-list lengths and missing imports at the earlier snapshot. The revised text uses only [length at most B](../formal/FrontierResearch/ContactWidth.lean#L268). The [order-two bound](../formal/FrontierResearch/ContactCostBound.lean#L21) counts positions. Page 10 separates deterministic breadth-first search from nondeterministic single-path verification at fixed order. It specifies binary indices. The field count, bit lengths and time argument are ordinary mathematics. No Lean time theorem or matching lower bound is asserted.

## Integration and remaining limits

Both earlier snapshots lacked the new aggregate audit. The [aggregate](../formal/FrontierResearch.lean) now includes the cost and totality modules alongside the combined checker. The [full log](../results/local-formal.txt) covers the exact [axiom inventory](../formal/audit.json) and fresh replay. The [standalone replay](../results/local-standalone.txt) checks the positive and negative criteria without the colouring theorem. The [verification notes](../notes/local.md) distinguish each run.

The [answer](../research/claims/C034.md) is exact for the displayed problem. The experiment inspects otherwise unused binding links. It gives no criterion based solely on ordinary beta traces, no completeness theorem for untagged failures, and no practicality guarantee. The reviewers identified no further counterexample. The limits on the source comparison, priority and complexity remain.
