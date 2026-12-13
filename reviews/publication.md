# Readability and mathematical fidelity of the article edition

13 December 2026 · [Previous catalogue](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/7cdc63be5e69ca6d84defa48c37153d9cece9a23/paper) · [First typeset draft](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/8cf40c387491241c026016bbd62a1311eee77ff1/paper) · [Publication checks](../notes/publication.md)

Two independent Codex readers inspected the old and new TeX before consulting the formal sources. They worked read-only, with no builds or edits. Neither reported a change of mathematical scope. These are internal reviews. The integrator assessed the changes below and checked the final sources and renders.

## Decision and structural results

[Reader 130](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/130) compared eight articles against [the pre-conversion texts](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/c965ec52b6d45d537b6b4c0b7aada7d1636ca5b1/paper). These eight sources are unchanged between that base and the previous catalogue.

- [Local decision](../paper/local.tex) keeps the positive-order theorem, the question at orders at least two, the proof strategy and all declaration links. The fixed-order bit complexity argument is on paper. Lean checks the bounds on positions.
- [Early rejection](../paper/early.tex) now specifies scanning the original term and at most one reduct. The reader warned that “repeat” could suggest iteration. The [driver](../formal/FrontierResearch/ContactEarly.lean#L17) supplies exactly one unit.
- [One successful run](../paper/contact.tex) separates the statement for orders at least two from the extension to one in [policyExact](../formal/FrontierResearch/ContactDecision.lean#L52). The observer, scheduling and finite budget qualifications remain.
- [Game](../paper/game.tex) keeps the numerical trace, challenge order and low-order boundary. The proof now tells readers where the two directions start. The [formal strategy result](../formal/FrontierResearch/BatchExact.lean#L214) also handles the lower orders.
- [Stopping bound](../paper/cutoff.tex) keeps B = 2^(n−1), R = 2N(B+1)(2^n−1) and K = N+16N·48^R+1. The final proof symbol now follows the concluding text.
- [Walks](../paper/walks.tex) retains the all-orders colouring theorem, with separate proof headings for the two implications. The sharper nine lists at two are justified in prose. We added explicit citations to the earlier inference work and [Wells's unrestricted result](https://www.sciencedirect.com/science/article/pii/S0168007298000475). The latter concerns the union of the orders. We checked the colouring equivalence itself in [Colouring](../formal/FrontierResearch/Colouring.lean#L79). The path criterion cited in the reader's report is an earlier ingredient.
- [Tables](../paper/tables.tex) retains the finite table construction and its lack of a negative stopping rule across the entire family. A misplaced space was removed.
- [Paths](../paper/paths.tex) now identifies which theorem the proof after the one-edit lemma proves. The low-order controls are unchanged.

## Reduction and shared calls

[Reader 131](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/131) compared the other eight papers with [6b2853e](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/6b2853eb28a0f1cffdf5b99f5a5a25dfc1f6b3d3/paper), identical to the previous catalogue. They checked the projection lemma split and the column inequality during revision.

- [Binding links](../paper/binding.tex) still distinguishes the Lean result on lists of probes from the adaptive argument on paper. The implementation counts trailing arguments.
- [Columns](../paper/columns.tex) now gives both conditions ensuring disagreement implies rejection and both predicates of an explicit sufficient family. The unchanged rows witness completeness. The selector and the two rows must have the prescribed forms.
- [Observation](../paper/observation.tex) defines the arity variant before stating the law. [Operations](../paper/operations.tex) and [Single use](../paper/single.tex) now define the repeated-domain notation before its first use.
- [Projections](../paper/projections.tex) has separately labelled proofs for the locked domain, abstraction and projection lemmas. The free-atom argument explicitly covers an empty set. [Sharing](../paper/sharing.tex) refers to the correct subsection instead of the lost fact number.
- [Partners](../paper/partners.tex) now defines the pruning map recursively, specifies the effect on bound indices and takes levels in the original bodies. The proof distinguishes the partial call providing the premise from both full calls to be contracted. A closed first domain is unaffected by the outer prefix. See [the prior review](partners.md) for both proof objections and the checked resolution.

The releases preserve the distinction between the displayed rule and the still unverified journal comparison. No result here resolves the [general direct-test question](../research/questions/Q002.md).
