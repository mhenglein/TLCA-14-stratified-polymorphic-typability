# Realizing mixed positions

14 December 2026 · [#260](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/260) · [base](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/d2f4034d751523f0554464f8f057dac27b4d9b80)

Assume n=p+2. First handle a row of optional closed domains. Give an empty position its own variable from a prefix of p+1 universal binders. Replenish this prefix under each arrow. Show that filling any one of its first p+1 empty positions is an allowed specialization. By doing so in descending order realize each comparison that preserves old domains and cannot add distant ones.

Next read [the intermediate data](mixed-lower.md) as such a row. Unmarked positions stay empty. A short marked position takes O=∀a.a, so any projection with enough room returns an instance of the required suffix there. A long marked position has one possible arity s. Give it a closed copy of the suffix starting s positions later. Define these copies by descent on remaining height. If a marked position is retained, any copied suffix lies beyond the last early position and the comparisons there go both ways. Thus its domain is unchanged.

Use the same prefix operations to expose one domain at an application and introduce one at an unused abstraction. Rebuild each supplied projection and each listed expression, then reassemble the whole collector block. Check that this process works without learning any unmarked long condition.

## Result

[The equivalence](../formal/FrontierResearch/MixedBuildExact.lean#L52) holds. The construction uses the same prefix operations for a short, copied or adjustable position. [At a retained mark](../formal/FrontierResearch/MixedBuildCompare.lean#L34) the short choice agrees on both sides. If a copy is needed, both sides have the same unique arity. Its entire target agrees by the reverse condition, since its start is past n−2. In particular no information from an unmarked long flag is needed.

[Supplying a projection](../formal/FrontierResearch/MixedBuildSupply.lean#L20) works even for several short marks on one position. After introducing its first input, obtain the type of the remaining suffix by opening O when short and by lookup when long. Add the skipped arguments. At [an application](../formal/FrontierResearch/MixedBuildExact.lean#L8) either a mark forces a long input and the extra comparison provides it, or there is no mark and the operator can take the argument directly.

All seven new modules and 35 targeted axiom lists passed on Lean 4.33.1 with one worker. Only propext, Classical.choice and Quot.sound occurred. The equivalence still quantifies over rows of positions. It does not yet supply a direct operation on terms. The next step is to remove those rows by least propagation with a bound on every input.
