# Two independent tables of binding choices

14 December 2026 · [#215](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/215) · [#217](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/217) · [Base](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/b32219057e6103a97e31c6a1fed79e753502b0a5)

## Question and test

Can one initial redex compare two independent closed lists of d choices among h binders? Work at n≥1 with the displayed opening rule. Use the [tables](../paper/together.tex) from [the single table criterion](../research/claims/C073.md) and [the selector with one normal entry per edge](../research/claims/C074.md). Give every graph on m slots its own closed normal argument R(G). This term abstracts the slots, then z, and applies z to all edge calls in reverse list order. Use zero for the last slot before z. Let P always return the first of k+1 inputs. Compare G and H by

    (λp z.z (p R(G)) (p R(H) I^k P^m)) P.

The exponents stand for lists of successive arguments, I being the identity. There is only one beta redex. Its arguments contain the two tables as separate regions. No binding edge crosses either table boundary.

## Route

1. [Extract a row](../formal/FrontierResearch/PairRow.lean) for every table passed at the receiver's single domain. The individual table proofs may use different quantifier rules.
2. [Use the passive table](../formal/FrontierResearch/PairExtract.lean) at the active input without changing the rest of the proof. Below k+2 the projection fixes its first domain. The same row must therefore work for both tables. By [C072](../research/claims/C072.md) their combined edges all lower one height by one.
3. [Conversely](../formal/FrontierResearch/PairBuild.lean) assign all slots at once using the common heights or, above the cutoff, one polymorphic projection. Both tables have the same input type for the selector. This proves the exact test on arbitrary pairs of graphs.
4. [For a word](../formal/FrontierResearch/PairLists.lean) take the chain i+1 → i for i+1<h. Add h+q → a(q) at every position q<d. Heights on choices are strictly increasing, so the two outgoing edges at each position force equal entries. When entries agree set the chain heights to their indices and the position heights to one plus the indicated index.
5. [Add r unused slots](../formal/FrontierResearch/PairMetrics.lean) outside each closed table, increasing m to h+d+r. These add no edges. Every extra outer lambda has an unused parameter. The exact sizes in constructor nodes are independent of the words. The total is linear in h+d+r+1 at fixed k.

The word theorem includes repeated values, the empty word, the singleton alphabet and all n≥1. At k=n−1 it is exactly equality. Above k+1 all pairs pass. This result concerns these programs only. The consequence for procedures on full binding graphs requires a separate model and proof.


## What is left after copying?

The [three cases](../formal/FrontierResearch/PairCopies.lean) exhaust every nonempty selection of the two occurrences. The tables and extra inputs are closed, so no selected occurrence can be inside them. Give each copy of the projection the type for its own table. A retained occurrence, if any, can use the parameter at the other type. A beta step uses separate projections as well.

[The result](../formal/FrontierResearch/PairChecks.lean) holds at one for both kinds of step on the comparison of any words. At order two and k=1, the lists (0,0) and (0,1) fail together. They pass together at three, and the first substitution already passes at one. The control includes any number of extra unused parameters.
