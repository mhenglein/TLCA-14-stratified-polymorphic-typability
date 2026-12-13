# Two paths and one common input

13 December 2026 · A015, C041, C042 · [Proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/00c14b4e328914a2f25596a33c5e7850f2f5e0ae) · [Paper as first read](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/59194ee8178556aea69acc3df46c4d8058e45451/paper/columns.tex) · [Revised proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/61e42a63a46ad9eef71326e6d92b555275c85bba/paper/columns.tex) · [Release record](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/121)

Two independent Codex readers worked without file changes or builds. This record distinguishes their readings from the integrator's checks. There is no outside endorsement.

## First reading

[Reader 123](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/123) started with the [question](https://tlca.di.unito.it/opltlca/opltlcasu21.html) and the paper before any Lean. The reader found the positive constructions and the order-three exception plausible, and stressed that a selector family leaves the general question open. They challenged the level of detail supporting pruning, the fixed selected type, simultaneous contraction and p ≤ q. The revision expands the transfer argument on page 3, the substitution and simultaneous normalization on page 5, and the all-uses argument and inequality on page 6.

The reader objected that changing every disagreement into an agreement defeats the lower bound. This would be a real problem if all permitted changes had to preserve negatives. In [Tests.reject](../formal/FrontierResearch/ColumnLimit.lean#L39) one witness suffices. [needPairs](../formal/FrontierResearch/ColumnLimit.lean#L73) assumes a rejecting choice for each singleton disagreement. Making both rows equal gives no such witness, and can be ignored. The original statement used “any”, which the reader read differently. Page 4 now explicitly requires a sound detector and a witness for every negative. This leaves the formal result unchanged.

## Source and declaration reading

[Reader 122](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/122) checked the [displayed rule](https://tlca.di.unito.it/opltlca/opltlcasu21.html) against [Syntax](../formal/FrontierResearch/Syntax.lean#L66) and the four new Lean files. The measurement applies to the original body, counts both arrow branches, respects shadowing and permits unused binders. They found no gap in the definitions or the numerical bounds. The incompatible order-one sentence remains a separate [source issue](../sources/README.md).

The reader checked that [peel](../formal/FrontierResearch/TailPair.lean#L45) includes the unopened case. The alternative in [dichotomy](../formal/FrontierResearch/TailPair.lean#L62) precedes both choices of use. The [actual function occurrence](../formal/FrontierResearch/TailGap.lean#L60) gives the needed lower bound. The [barrier](../formal/FrontierResearch/TailGap.lean#L79) applies with open, non-normal arguments at every order, subject to the specified returned call. The reader confirmed the sharp matching threshold and both sets of controls. The joined case needs matching prefix and suffix lengths and the two fixed entry choices. The normal-answer relation is existential. The separate unique paths justify evaluating both calls on this family.

The equality p = q alone yields no sufficiency claim. C042 proves it for the ordered list of distinct fresh arguments. Neither review treats the general [question](../research/questions/Q002.md) as settled.

## Integrator checks

[Clean reproduction](../results/tails-check.json) passed infrastructure, E001, formal and gate on Lean 4.33.1 with two Lean threads requested. E002 was outside the schedule. The [audit and kernel check](../results/tails-formal.txt) covered 1,429 declarations and 192 modules. The 38 new declarations use only the standard dependencies recorded individually in [audit.json](../formal/audit.json). Later editorial changes do not change Lean sources. The revised [PDF](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/61e42a63a46ad9eef71326e6d92b555275c85bba/output/pdf/columns.pdf) rebuilt from a clean archive with all seven pages identical at 72 dpi and with the same text and 58 links. The integrator inspected the pages and verified the pinned declarations. [Build instructions](../docs/reproduction.md)
