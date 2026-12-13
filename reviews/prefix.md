# Readings of How many arguments must move together?

13 December 2026 · [Article](../output/pdf/prefix.pdf) · [LaTeX](../paper/prefix.tex) · [Combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/052364143136841b0d3430613258399897274adf) · [Release](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/173)

Two separate Codex agents read the [original statement](https://tlca.di.unito.it/opltlca/opltlcasu21.html) first. The [manuscript reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/174) had the paper alone. The [source reviewer](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/171) checked definitions and proof dependencies. Neither reviewer ran builds or edited files. The integrator did the verification below.

## Source reading

The first source pass confirmed the side condition on the quantified body before substitution, the empty maximum and shadowing, and the distinction between free atoms and bound references. It checked the count of copied arguments, the extra places and arity condition separately. The [sharp example](../formal/FrontierResearch/PrefixSharp.lean#L93) meets the latter with equality. The construction accepts open M, including unused free slots. The reviewer found no mismatch in the declarations and asked for precision about the alarm on an endpoint and the two kinds of final step.

The first report entertained interpreting the order-one remark as normalization. The redex I I refutes literal normality. The [projection theorem](../formal/FrontierResearch/Trees.lean#L142) at k=0 gives a second control. D I fails at one and has just two contractions to I, so even strong normalization is insufficient under the display. No inference about the journal text is intended.

## Manuscript reading

The first draft for both readers has Git blob 6912545075d6d30f1c740aea5aae3763a09252ba. The manuscript reader recovered the initial one-redex witness, the need for the surrounding D in the sharpness argument and the route through the split term. The report stressed that this is a hierarchy for one specified class of paths and asked for fuller derivations and an explicit overlap argument. It also reported a reversal of the result types. Checking the original lines 483–496 against [share and strict](../formal/FrontierResearch/UsedExact.lean#L35) showed that the reported and written assignments already agreed. The long left call returns R and the short right call returns B. The first-step proof instead gives the left copy B → E to consume the right copy B. The revised article displays the two sides explicitly.

The revision added the missing context argument and a proof by induction along the target path. It states which tree each site comes from even when one contains the other. It also expands pruning, exchange, distribution, the projection threshold in both directions, the order-one control and the distinction between the original term and subsequent reducts. The scope is explicit from the abstract onward. The historical order-one wording remains unresolved. The two displayed-rule controls above are enough for the present claims.

The source reader separately confirmed the unchanged first draft’s type rule, the indexing b−1 in the construction, the bounds b and b+1, the same-occurrence example and the finite maximum argument. The reader confirmed that the example with an internal contraction only precludes extending the top-exit claim to arbitrary exits on arbitrary S.

## Second and final readings

On revision c82fa0c1a68b3fb582fd2738b7f2d79b4ba95366 the source reviewer checked the shared and separate call types against offer, share and strict, the trimming and placement proof, both directions of the projection threshold and the parameter law. The arithmetic of the pending identity and the two independent contexts agreed with the proof revision. The manuscript reader confirmed both call calculations and the order-two example, including the five sealing lambdas. That reader described the call directions as corrected. Our comparison above distinguishes an improvement in presentation from a change to either type.

The manuscript reader still wanted an explicit induction for the modified source when it contains the target, a low-order statement independent of the path lemma, a precise argument about the terminal variable of a self-call and an explanation of what closing a slot means. The final [LaTeX](../paper/prefix.tex) has Git blob 17ade508a6760ef95aca0fb3c599cbd24ed2b634. It gives the induction at each ancestor, states the first-domain result for every order and proves the domain-path lemma separately. Closing keeps the raw indices literally unchanged, because those positions become bound. The proof links intentionally stay pinned to the combined Lean revision, checked at their declaration lines.

The manuscript reader reread these four changes and found them coherent. The reader suggested repeating the reduced-witness hypothesis and spelling out the base case of the path length. The proof already chooses a reduced witness before moving the source. It defines length by counting arrows, so an atom has count zero, and specifies the prefix before the first arrow. We retained those conventions. Both reviewers' reading concerns the displayed rule. Neither the historical ambiguity nor the general problem in [#111](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/111) is resolved by this article.

## Reproduction

A clean checkout of [the proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/052364143136841b0d3430613258399897274adf) ran `python3 scripts/reproduce.py --formal --output <fresh-directory>` with one Lean worker. The [manifest](../results/prefix-check.json) and [replay](../results/prefix-formal.txt) cover Lean 4.33.1, 261 modules and 1,916 named exact axiom sets. All 273 formal inputs in the manifest apart from the documentation file formal/README.md still match by SHA-256. The 45 infrastructure tests and E001 passed. The optional timing run E002 was not scheduled.

The [publication record](../notes/publication.md) covers all eleven pages and the standalone source package. See [checksums](../results/publication.json). These tests are independent of the proof of the two strict inclusions.
