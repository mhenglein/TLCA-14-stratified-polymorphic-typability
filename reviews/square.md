# Independent review of two copies of one normal form

13 December 2026 · [A020](../research/approaches/A020.md) · [C050](../research/claims/C050.md) · [C051](../research/claims/C051.md) · [Integration](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/150)

## Reconstructing the proof from the paper

The [blind reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/151) read the [original question](https://tlca.di.unito.it/opltlca/opltlcasu21.html) and the manuscript at Git blob `d2d3d1c258b45a23accf34198f5a784a69ec706f` before seeing any formal proof or earlier review. The reader reconstructed the four strong beta contractions, the two choices of X in S(X), the common context for F and B, the costs one, two and three and the I I control. The first reading found the proof incomplete on the page. In particular an assumption ∀a.a can change its first-domain depth when opened. The argument had to explain why this possibility was excluded. The reader also questioned the compressed reduction proof, the scope of the rules and the handling of unused slots.

The revision at `69204ea9131785435f1619f2e8a9a953c7790bb0` states both quantifier rules, the three term rules and the precise free-variable restriction. It gives a shorter independent proof of preservation. Substitution of types preserves the derivation shape and the level test after freshening. Only adjacent generalization and opening need cancellation for this argument. The paper also spells out the application transformation through the final quantifier rules. We retain the displayed system and the [volume correction](../sources/README.md). We make no claim to have compared all rules with the 1994 journal text.

On rereading, the reader accepted the repair to the terminal-variable argument, the shortening proof and strong subject reduction. It requested an explicit contradiction at the two uses, and a clearer boundary between Lean and the shorter paper argument. The final text at `7e01f458b4469101b44149cacb27403cb22cfceb` gives both. The reader also suggested that the second use must grow strictly. We disagree with that stronger assertion. For x at ∀c.S(c), opening the argument use at a fresh atom preserves depth. Its weak lower bound suffices. Since the operator use has one more arrow than the argument use, the operator must grow strictly.

## Source and formal statements

The [separate source reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/149) started from the TLCA question and the [component proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/775ba023890d37e17b715210ab04a2979a9145f5/formal/FrontierResearch), without earlier reviews. The reader checked the level test before substitution including shadowing and vacuity, the shifts at both fresh binders and the surviving second B. One outer contraction and three under lambdas are essential. The computation is a selected strong reduction. The proof permits F and B to have the same free names. It requires one context for both application premises.

The reader checked the choice of Q, R and the two arrow levels below the generalization, the first-domain obstruction, the exact two lists of use addresses, the sparse open input, shared free variable and divergent controls. There was no claim about arbitrary two-argument calls. The reader noted missing aggregate imports and audit entries in the component branch. The [integration revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/d85dac8aea6cbcea584f376dc1b2d3d51c00b2ce) includes the three modules and all 24 new named results.

The source reader compared the final manuscript blob with the integrated proof and found no mismatch of statements. The paper's direct shortening and path arguments and Lean's stronger shape restriction are separate proof routes. The distinction is in Section 6. One construction serves every order, with the square equivalence asserted only at n ≥ 2. The four-step law separately applies at one.

## Evidence and scope

- [Clean checkout](../results/square-check.json) and [formal check](../results/square-formal.txt) at `d85dac8aea6cbcea584f376dc1b2d3d51c00b2ce`. Lean 4.33.1 checked 1,632 exact axiom lists and replayed 218 modules in a fresh kernel. The scheduled experiment E001 ran. E002 is a separate set of measurements and was not scheduled.
- [Publication checks](../notes/publication.md#two-copies-of-one-normal-form) cover the [seven-page paper](../output/pdf/square.pdf), the [source](../paper/square.tex), all declaration links and the standalone archive.
- Both directions are proved for the image and for the four specified steps. The smaller application can still be as hard to classify as an arbitrary term. There is no general direct decision procedure in these claims. [Q002](../research/questions/Q002.md) remains open.
