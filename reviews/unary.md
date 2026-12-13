# Independent review of the unary query bound

13 December 2026 · [A019](../research/approaches/A019.md) · [C048](../research/claims/C048.md) · [C049](../research/claims/C049.md) · [Integration](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/144)

## Paper before proof

The [blind reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/146) read the [original question](https://tlca.di.unito.it/opltlca/opltlcasu21.html) and then only the paper at Git blob `7d2376c3aa5a1ec296c456e8ddf8bb2924d6c74a`. The reader independently recovered the receiver on words, the hidden argument in the mixed pair, k=n−1 and the counting contradiction with h=d=m⁴+2. The reader accepted the count and objected to relying on a short citation of the exchange result at the crucial converse. It also requested a clearer definition of the graph and the finite summary, and raised the volume mismatch in the source.

Changes in `7bc54e29b27e31b4b7e1851eece3cfe287d48624` include the following.

- Section 2 now gives the complete displayed system and both types in the I I control. We leave the intended small-order prose unsettled. The [bibliographic evidence](../sources/README.md) supports volume 109 despite 110 on the TLCA page.
- The basic lemma gives the trimming and cancellation argument, contraction, typability of normal forms and the obstruction in D D. The proof of Lemma 4.1 now shows why **every** reduced proof has one unchanged first domain at the two calls. It explains why the inner quantifiers on ignored inputs do not change that conclusion.
- Section 5 separates node kinds, the unbounded index and finite annotations. It states the direction of every graph edge and excludes free set parameters. Replacement only needs equal size and matching summaries. Shape is an extra condition on matched states, available separately for the words.
- The receiver implication is directed for an asymmetric comparison. Either direction is available for the words by choosing the receiver for the appropriate link. The binary conclusion concerns reconstruction on closed inputs, given the syntax tree shape.

On the second reading the reader accepted the level calculation, indexing and finite count. The remaining concerns were a compressed proof of the facts about derivations, the intermediate term after exchange, explicit coding of kinds, and whether the source meant normalizability. The final version at `af26f66214b428df7df6b65ddb7ee7546b5a0636` separates Definition 3.1 and Lemmas 3.2–3.3. It displays the exchanged redex, gives the kind coding by sets and includes both ordinary redexes. The suggested normalizability readings fail on [D I](../formal/FrontierResearch/Low.lean#L141). Its unique reduction terminates, yet order one rejects it. We therefore do not adopt either reading.

In the final reading the reader found no concrete mathematical error. The reader accepted the guard, the two negative controls, kind coding and binary boundary, and still found the trimming and terminal-occurrence arguments compressed. They require freshening before substitution. The text specifies freshness for the whole proof when deleting a binder and freshening before specialization. See also [the reduction theorem](../formal/FrontierResearch/Normalize.lean#L117), [contraction](../formal/FrontierResearch/Contract.lean#L69) and [the internal occurrence obstruction](../formal/FrontierResearch/HiddenExact.lean#L54).

## Source before paper

The [separate formal reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/145) read the TLCA statement and the [ten files at the component revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/498d09b8e9b9575dd563930f0ca07cca365e1a73/formal/FrontierResearch). The reader checked the count including h=0, d=0, aliases, scope during substitution, the order-one miss and the unrestricted hit. It also examined context substitution, [Determines](../formal/FrontierResearch/BindingLimit.lean#L71), arbitrary set choices, mark offsets, the unmarked position, the exponential bound and binary recovery. It found no counterexample to the formal statements.

The reader objected that the Lean theorem alone gives no translation for arbitrary MSO formulas. We agree. Section 5.1 supplies that separate ordinary argument, including singleton sets, the root, node kinds and following the binding edge to a marked lambda and its child. Section 7 states the formal boundary. One register for the hole in [Tests](../formal/FrontierResearch/BindingTest.lean#L19) allows any number of occurrences of that register, including none. It supplies the same closed program at each occurrence. The theorem excludes exact decisions already on closed inputs. It makes no claim that open inputs can be reconstructed from shape and binding alone.

On reading the manuscript at `269dcffaa07fa7510c9d1fa5e3c09cb4c12a807b` the formal reader accepted the singleton translation, the treatment of the projection, the distinction between indices and annotations, and contexts with repeated holes. The final expansion of the preliminary arguments leaves the main statement and Lean theorems unchanged. The reader stresses that the translation itself is outside the kernel check. We retain this qualification. Neither the number of bound variables in one formula nor the complexity of the final decision is bounded by the theorem.

## Independent literature check and integration

The [third reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/143) searched for previous work. The integrator compared the [primary sources on composition and binding graphs](../sources/README.md#logic-on-binding-graphs) with our actual observations. There is no priority claim.

The [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/88da5b7665f571cb7d112dc69a639bc2869a8c24) keeps both component proofs unchanged. The [clean checkout](../results/unary-check.json) covers the base tests and E001. The [fresh replay](../results/unary-formal.txt) and exact axiom checks used Lean 4.33.1 with 215 modules and 1,608 audited declarations. E002 was not scheduled. All three readers were read-only agents. The integrator checked the [standalone publication](../notes/publication.md#questions-at-every-node).
