# Independent review of the one-redex reduction

13 December 2026 · [A018](../research/approaches/A018.md) · [C047](../research/claims/C047.md) · [Integration](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/138)

## Reading the paper first

The [blind reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/140) read the [TLCA statement](https://tlca.di.unito.it/opltlca/opltlcasu21.html) then the manuscript at Git blob `2d064a7f7a483dd3cb01518ffb4fff1a4033eb0a`. This was a fresh agent with no prior reviews, notes, Lean, builds or other material. The reader reconstructed closure of free variables, splitting, the two calls, exchange before contraction, recovery even for a divergent input and both ways of typing the calls. The report correctly distinguishes the common input C below the threshold from independent uses of the projection at and above k+2.

The reader checked the last failing and first passing levels, the four and five steps at k=0, and the opposite answers at two for k=1. Its account of the interleavings includes the optional right step and the final erasure. It flagged two compressed arguments. [Lemmas 2.1 and 2.2](../output/pdf/short.pdf#page=3) now give the reduced-proof invariant, substitution, contraction, the context at each call and the reason each opening preserves the whole first domain. The projection has **k** ignored inputs and one additional first input. The returned occurrence is under k+1 arrows in total. The arithmetic in the first reading used the correct k+2 threshold despite an extra ignored arrow in its prose.

The reader rechecked the expanded argument at `d9fd1adc5e1fd3b680d9e7d87814b8add1e7e5d3`. We then made the deletion condition explicitly j=0 or j>n, retained j=n, specified the induction on strict subproofs separately from substitution, defined opening and the outer prefix, and spelled out binder freshness. The arguments may refer to p. Both occurrences at the heads must refer to the same external p, and their paths cross no lambda. There is no need to forbid p inside the arguments.

The final reading at `8b3799d07ddbad2c4026506cd0dd803b12b7bb9b` accepted the edits and the explicit transfer corollary. The reader noted a remaining dependency on the cited joint reduction lemma. The companion recalls the argument without repeating all its auxiliary substitution identities. The phrase “exactly one redex, at the root” in Definition 5.1 describes the initial term. Equation (2) illustrates why it need not hold in the next term.

## Reading the source first

A [separate agent](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/139) read the original and the [five proof files](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/6af1ddd0bca78d2ea9e18f54ebd122d977779d0e/formal/FrontierResearch) before the paper. It checked closure of sparse free slots, index shifts under lambdas, the level-two identity openings, the direction of the exchange, independent high-order instantiations, uniqueness of the root redex, termination and both maximal lengths. It also checked the two directions for arbitrary terms and the divergent control. Neither the colouring theorem nor the contact criterion enters the argument.

In the follow-up comparison the reader found no substantive mismatch. We resolved the following points.

- [sides](../formal/FrontierResearch/HiddenExact.lean#L20) directly treats the immediate children. For a deeper proper subterm apply [Typable.inside](../formal/FrontierResearch/Contract.lean#L87) in the chosen child. The verification section links that separate result and specifies the paper step.
- The TLCA page prints volume 110. The [volume index](https://www.sigmod.org/publications/dblp/db/journals/iandc/iandc109.html) and [source note](../sources/README.md) support volume 109, pp. 115–173. We kept 109. That metadata does not settle the journal conventions. We do not infer an alternative meaning for the order-one prose. I I refutes its literal reading under the displayed rule.
- The conclusion of this companion is a reduction. It leaves [the direct test](../research/questions/Q002.md) open. The earlier [machine result](../research/claims/C034.md) stands separately.

## Checks by the integrator

The [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/a6f34f1740d6c79261186f897f7abbb4a7049ada) retains the reviewed five modules unchanged. The [clean receipt](../results/short-check.json) covers the base tests, E001, exact axiom audit and [fresh replay](../results/short-formal.txt) on Lean 4.33.1. E002 is a separate measurement and was not scheduled. Both readers worked read-only. The integrator also checked the [standalone build and renders](../notes/publication.md#one-closed-redex). Section 5 gives the transfer as a separate corollary with the exact hypothesis of [transfer](../formal/FrontierResearch/HiddenExact.lean#L49).
