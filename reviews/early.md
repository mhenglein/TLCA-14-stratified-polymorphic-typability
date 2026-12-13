# Reviewing the smaller cutoff and early rejection

13 December 2026 · [A011](../research/approaches/A011.md) · [C029](../research/claims/C029.md) · [C030](../research/claims/C030.md) · [C031](../research/claims/C031.md)

## Independent readings

The [paper reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/82) started with the [original statement](https://tlca.di.unito.it/opltlca/opltlcasu21.html) and [draft](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/dd789f9f8efeae57b84229b67e079fb9d15a679c/paper/early.tex), without opening Lean. The reader reconstructed the two tests, subject reduction, the two endpoint lists, the fee bound and the I I arithmetic. The reader found no counterexample but judged the proof too compressed. This reading assumes the earlier contact and normalization results.

- The reader objected that exposure cannot preserve weights because the example changes 48 to 1176. The distinction is essential. Exposure opens with atoms only. It does preserve every arrow weight. An opening with a compound type can change an ancestor. The [revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/f5f4200bca0949ac838f12233ffbcac250c5344e/output/pdf/early.pdf) states both facts explicitly.
- The reader requested the exact private cut, depth boundary and the case n=1. Page 4 now states the backward invariant below the j pending binders and explains why a legal substitution at depth n−1 can replace a leaf but cannot reach below another arrow. At one the private and common cuts agree immediately.
- Pages 2 and 3 now distinguish free atoms from internal leaves, cover non-normal bodies, explain the free terminal leaf case by the context and [Feed.bound](../formal/FrontierResearch/Spine.lean#L144), and explain why the same pruned type reaches both sides of the redex. The text also specifies traversal under binders, shadowing, the order-one discrepancy and both strict inequalities.

The paper reader rechecked the revised text at f5f4200 and found no remaining paper-level blocker. The reader still found the private cut induction compact, but judged its invariant clear enough to check.

The separate [source reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/81) checked [the proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/3649ac6b686156a4d6127443843d24339d182ee5) against TLCA, including scope and capture, the elimination test, both endpoint cases, the job prices and the imports. The reader reported no counterexample and requested an explicit definition of local closure. Page 3 now states that free atoms are allowed and dangling bound references are forbidden.

The source reader also flagged missing audit entries and ledger records at the proof-only pin. [Audit commit](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/93c35f2bb1400a0473bfe585870aace384517fcb) includes the new exact statements and helper theorems. [The next combined checkout](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/4ff6a4c45e5e9846488d5876ca719ca0c8652d83) contains A011 and C029 to C031. EarlyExamples deliberately imports only the driver. The proof aggregate imports ContactEarlyTests, which imports ContactEarlyExact. The isolated build and full replay check the two boundaries separately.

## Integration checks

The [Lean revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/3649ac6b686156a4d6127443843d24339d182ee5) uses the [displayed TLCA rule](../research/problem.md). Early.refute returning true means a proof of rejection. Early.verdict returning true means a proof of typability at a positive order. This difference matters. [Early.never](../formal/FrontierResearch/ContactEarlyExact.lean#L25) uses soundness of successful runs without using the cutoff. Early.agrees uses both directions of the complete decisions. Acceptance after a preview miss always concerns the original term.

| Challenge | Evidence |
| --- | --- |
| At order one a call needs one mark even though a send needs none | [Separate root case](../formal/FrontierResearch/ContactCutBoard.lean#L10) |
| The old weight of a parent can disappear | [One opening](../formal/FrontierResearch/ContactCutTests.lean) and [two openings](../formal/FrontierResearch/ContactCutTests.lean#L30) |
| A leading universal can itself be removed | [Skip the j binders still to be opened](../formal/FrontierResearch/ContactCutInterior.lean#L29) |
| A binder is unknown during an ordinary check and marked during a forced check | [Two environment extensions](../formal/FrontierResearch/ContactClashProof.lean) |
| Rejection after reduction uses only the forward implication of subject reduction | [Contraction](../formal/FrontierResearch/ContactEarlyBarriers.lean) and [soundness](../formal/FrontierResearch/ContactEarlyExact.lean#L8) |
| Passing the one-step check can miss a negative | [Explicit counterexample](../formal/FrontierResearch/ContactEarlyTests.lean#L36) |

The numerical example on page one counts three sends and one call for I I. The direct redex sends once and consumes the left lambda. The two variables each send once. Only the right lambda posts a call. This gives 6 + 25 · 48^7 at order two. The [earlier test](../results/cutoff-run.txt) checks the first acceptance at ten.

## Verification

- [Clean checkout](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/4ff6a4c45e5e9846488d5876ca719ca0c8652d83) passed 45 infrastructure tests, E001, 1,070 exact axiom checks, replay of 133 modules and fresh replay with the Lean kernel. [Receipt](../results/early-check.json) · [Formal log](../results/early-formal.txt)
- Of the 49 added audits, two use no axioms, twelve use propext, fifteen add Quot.sound, and twenty also use Classical.choice. No old allowed set changed. The graph corollary strictTwo retains its statement in [Tables](../formal/FrontierResearch/Tables.lean#L296).
- The [isolation build](../results/early-isolation.txt) omits the type language from the executable and all graph and colouring files from the proof. [The examples](../results/early-run.txt) run separately from the kernel checks. See the [procedure and timing limits](../notes/early.md).

These are internal checks. There is no external peer review, priority claim or additional comparison with the 1994 journal text. Practical worst-case performance is still open.
