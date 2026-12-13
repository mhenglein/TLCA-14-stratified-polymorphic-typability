# Independent readings of the self-application results

13 December 2026. Internal, read-only Codex reviews summarized by the integrator. No external referee or priority claim.

## Quantifying over all paths

[Review 24](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/24) checked [af931ec](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/af931ec73130858d0ba6314419324635350a14b0) against the displayed rule and the source notes. It found no counterexample to the returning-call obstruction, including arbitrary arguments, extra type rules, and k = 0. It checked both instances in the matching construction and the forced reduction under lambdas.

Two objections mattered. The component alone was outside the aggregate and axiom audit. Also a Chain asserts a unique next step recursively. It did not explicitly quantify over arbitrary maximal reductions. [Issue 26](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/26) added a [separate arbitrary-path statement](../formal/FrontierResearch/Maximal.lean#L61), including infinite paths. Combined import, audit and replay are recorded in the [clean receipt](../results/operational-check.json).

## Reading the paper before the code

The first [paper reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/25) read the TLCA display and [four-page paper at c4f7f54](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/c4f7f5442ab27e4cbdd4479efa892b158258bbef/output/pdf/operations.pdf) before inspecting EtaRun and Maximal. The reader reconstructed the normal-endpoint dichotomy, both instances of the positive eta construction, and the proof that each arbitrary prefix has a complementary suffix. The added theorem excludes an infinite path. The reader did not claim to audit every Lean module.

The reader objected to compressed steps in the projection case, the typing of non-returning heads, low-order rigidity, identification of the common type, preservation of first-domain length and the two opening levels. The [revision](../paper/operations.tex) states the projection hypotheses and construction, the induction and shape invariants, how pruning fixes the common type, why the strict length gap persists, and the costs three and k+2. It also makes explicit why fresh variable substitution preserves normality. The paper continues to cite the projection and normalization lemmas.

## Source and declaration comparison

A separate reader compared the displayed level rule with [Syntax](../formal/FrontierResearch/Syntax.lean), checking absent variables, both arrow branches, opening the quantified body, scope, freshness and open terms. The reader matched the claims to the order-two test, barrier, eta, path, low-order and trace statements. The ordinary redex I I still refutes the printed order-one converse under that display. The [journal qualification](../sources/README.md) remains.

The reader identified an unavailable cross-link on the previous main, ambiguity in the total number of bans, a confusing reference to three reductions, and ambiguity over the type of an example body. We pinned the link, stated the quadratic total and linear per-vertex counts, identified the three pruning observations, named the body and clarified shadowing. The integrator checked the revised page images and all code targets. See the [render record](../notes/paper-ops.md).

None of these readings establishes a characterization of general computations by untyped reduction.
