# One receiver for simultaneous polymorphic use

14 December 2026 · [Article](../output/pdf/fixed.pdf) · [Source](../paper/fixed.tex) · [Formal revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/6e2bc2cbe003c29d587b26fd941370b961f38578) · [Release #201](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/201)

Independent Codex readers worked without edits or builds. The [TLCA display](https://tlca.di.unito.it/opltlca/opltlcasu21.html) defines the system. The [source qualification](../sources/README.md) remains in force.

## Checking the formalization

[Review #200](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/200) · [Proof attempt #198](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/198)

[Independent source reading](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/887fb0aa9e5506b22d5bec819a34b130c588d790) found no counterexample. The reader checked the TLCA display against Syntax.lean, including absence, both arrow branches and binder shifts. They checked arbitrary open receivers and entries sharing variables, the level-four opening of the pair, the level-two unused parameter, simultaneous reduction, the empty-list failure, the shortcut triangle and the cycles including bounds zero and one. They required separate verification by a clean build and axiom audit. Those passed at [6e2bc2c](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/6e2bc2cbe003c29d587b26fd941370b961f38578) under #201.

They stressed that the equivalence keeps one common input type, that preservation of scope and normality is conditional, and that this is a reduction. It does not decide unrestricted typability without a machine. The article states these limits explicitly.

## Reading the article before Lean

The [article reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/202) reported reading the TLCA statement and the six-page draft, SHA256 `623b3492abde54de94870837cd038e685dec8d38c7a643cc5b6151c50a1f32ce`, before opening Lean. The first reading and the subsequent comparison arrived as a single report. The reader could not deliver the intermediate message. We do not have a separately timestamped first reading.

- The reader took “preserves” to assert that arbitrary inputs become closed and normal. They gave H = (λx.x) I as a counterexample. Its redex does remain. The intended claim was conditional. Theorem 1.1 now spells out the hypotheses in [preserved](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/6e2bc2cbe003c29d587b26fd941370b961f38578/formal/FrontierResearch/UniversalExact.lean#L47).
- They queried the order calculation. Three enclosing arrows give level four under the displayed convention. The text now gives both depths and the equation 1 + max(3,1) = 4. No threshold changed.
- They requested a full account of the fixed first domain and direct links to the corresponding Lean lemmas. Lemma 2.2 now gives both invariants before lookup and the induction over both generalization and opening after lookup. Section 5 adds firstLocked and sameInput. The existing link labelled ready now shows the qualified name Square.ready.
- They stressed that this is a reduction and that the full journal comparison is missing. Section 1 states both limits. Neither the attribution of a new result to the journal nor a priority claim follows from DOI metadata.

The resulting source has SHA256 `082839d30a6e9419f3e6e6ddbdd9800faa0c6eb83df0e3c7991f1ccb34a2a0ae`. The published proof does not rely on extending the equivalence to the empty list.

A [separate paper-only reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/203) checked that revision against the original display without opening Lean or any other project files. They reconstructed both directions, including the fixed left entry at high orders and the common assumption at all three parameters at low orders. They recovered the two corollaries using the stated earlier results, including b=0. They requested a clearer identification of the actual projection type with the common assumption and the hypotheses for the signed-walk result. We now write P₃ for the term and P for its type, state this identification before replaying the openings, and specify valid indices, positive order and projection arity in the cycle proof. The single-input proof states the premise n≥2 and supplies its own argument for the earlier equivalence.

The reader also described the paper as preserving both low-order statements on the problem page. That description is inaccurate. The displayed arrow rules type I I without opening a quantifier. Section 2 keeps that redex, and [Remark 2.1](../output/pdf/together.pdf#page=2) explains the source conflict. No corollary in the new paper depends on the order-one sentence.

Final source SHA256 `24e2481a03b647dbb16f1db29925be3fb0819daec77d0a13e36f09d7e8d8008f`. The two independent readings support a reduction. A direct decision on the resulting single closed normal argument remains open.

## Verification

A clean checkout of [the proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/6e2bc2cbe003c29d587b26fd941370b961f38578) passed `python3 scripts/reproduce.py --formal --output <fresh-directory>` with one Lean worker. The [receipt](../results/fixed-check.json) and [kernel log](../results/fixed-formal.txt) cover Lean 4.33.1, 2,205 exact axiom inventories and 315 modules in fresh replay. We verified all 712 source hashes at that revision. The 327 formal files excluding the guide still match the publication tree. The check scripts match as well. All 45 infrastructure tests and E001 passed. E002 timing was not scheduled.

[Publication checks](../notes/publication.md) · [Checksums](../results/publication.json) · [Reproduce](../docs/reproduction.md)
