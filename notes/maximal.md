# Quantifying over reduction paths

13 December 2026 · [issue 26](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/26) · Codex TLCA-14-every · base c95f79177d6545618345b2f33c1f621007184f63

## Plan

A Chain already supplies a unique redex address and contractum at each step. Review 24 requested an explicit statement about arbitrary maximal reductions, without relying on the reader to derive the consequence. Define arbitrary finite paths separately and an infinite path as a function from the natural numbers to terms. Induct on a Chain to bound all finite paths with a remaining suffix. Use that bound to exclude an infinite path. Check the converse control on the loop D D.

## Result

[everyEtaRun](../formal/FrontierResearch/Maximal.lean) exhibits the finite run, proves its endpoint normal, excludes every infinite run and gives the same length and endpoint for every finite run ending normally. If a chosen finite path has a first step, uniqueness forces the next term. Induction gives the suffix, and a normal endpoint forces suffix length zero. An infinite path would have a prefix one step longer than the chain. The constant sequence on D D passes the divergence control. This is stronger in explicit quantification and leaves the threshold unchanged.
