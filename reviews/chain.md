# Following first arguments under self-application

14 December 2026 · [Paper](../output/pdf/chain.pdf) · [LaTeX](../paper/chain.tex) · [Proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/2f13b8d83ec92333599133d1a8de6d158e81d7db) · [Release](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/188)

Independent Codex readers examined the proofs and manuscript without editing or building. The [TLCA display](https://tlca.di.unito.it/opltlca/opltlcasu21.html) is the reference. The checks below are separate from their readings.

## How many inputs can the old paths keep?

The [path reviewer](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/185) checked [the five modules](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/f12fd5a758d8d4ae0762af8986afae960049d186). Both directions use the original path relation, including the single redirection at width zero. The target arity bounds and the guard force equality in the large-width case. The erasures preserve binding links, even for a source inside the old call. The shared typing uses one free hole repeatedly at different instances. For arbitrary M only the implication from the contracted term to M is needed to expose a failure. The order, width and nonmembership conditions are all essential. A test of the current term is outside this lower bound.

The original unrestricted invariant in [the preliminary note](../notes/lastpath.md) would be false. The all-width invariant requires n ≥ k+2. At the smaller orders a sufficiently wide transfer can leave the final identity intact. The reviewer found no remaining mathematical objection. They noted missing aggregate imports and audit entries on the individual proof branch. The [combined revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/2f13b8d83ec92333599133d1a8de6d158e81d7db) includes them.

## What does one self-call force?

The [source reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/186) checked the displayed problem before [the nine modules](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/812b60dc58c81bde18937bbd8540ebb1be8c5866). Both arrow branches contribute to level, a missing variable has level zero and only the bound variable in the quantified body is tested. The reader reconstructed the shift of one position between the two uses, the strict bound on existing positions, and the separate proof at the terminal position. The proof starts with a reduced witness. One cannot assume those properties in every raw derivation.

The reviewer recovered the charge at the last projection and verified the exact lower and upper bounds including height zero. A single scheme is instantiated twice. The square can use two independent types already at zero. The example with no self-call rules out dropping the premise on exchange. The exchange only crosses application edges. The count also descends under lambdas, keeping the binding link.

A [separate proposal](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/187#issuecomment-7683605898) to count every lambda and argument edge fails on λf.λx.x f. Requiring an order greater than three contradicts [membership at two](../formal/FrontierResearch/FirstBlock.lean#L73). The refutation concerns this proposed count.

## Reading the paper before Lean

The [paper reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/189) used only the original and the article. From the first draft (Git blob 8f41b33a48a898fedc21aeaaf3b7975bfa93372d) they recovered the family, both instances, the square and the arithmetic of the lower bound. They requested a more explicit reduction of proofs, the position induction, the common-domain argument, the self-call premise on exchange and a formal definition of the walk.

They withheld approval of the width proof. In particular copying the entire long row would lose the very last identity. The revision distinguishes the proper prefix from the full row, identifies the designated exit and separates it from the reductions used to prove failure. It gives the common type for p, explains closure and splitting, states the preservation hypotheses, and expands the unused-parameter case.

The reader also queried the citation and links. The [DOI record](https://api.crossref.org/works/10.1006%2Finco.1994.1015) gives volume 109 and a title different from the list's reference to volume 110. We retained the DOI metadata and explained the difference. We have not checked the journal text. The declarations are pinned to the combined proof, which predates the paper. The final links were checked against those exact lines.

On rereading the revised draft (Git blob 2f3d4f7bc40211e1ea21c411e7b0601d7b72d48c) the reader accepted the changes but still queried a putative typing of I at P → O, with P the polymorphic identity and O the universal leaf. No such typing is used. The [final article](../paper/chain.tex) (Git blob 1663763e726c588eb03832b5ceb0388e5f6c6da1) separates the rows and three cases explicitly. The uncontracted original needs the shared construction only when M passes. After contraction the short row alone uses T_O and stops before the last input. The independent long copy asks for P → P there. For distribution a broken link permits O → O. For the full copy the final input is the free slot instead of I.

The reader withdrew the objection on rereading those cases, including preservation of the final I in the proper-prefix copy. To clarify the remaining notational suggestion, the modified short result for distribution is k inputs of type P followed by (O → O) → R. In the contraction case no assumption about M is needed. The long row with result J_O → E consumes its argument by application alone. The opening of R is used in the shared cases. No general converse is claimed for the trace condition.

## Verification

On a clean checkout of [the combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/2f13b8d83ec92333599133d1a8de6d158e81d7db) one Lean worker ran `python3 scripts/reproduce.py --formal --output <fresh-directory>`. The [receipt](../results/chain-check.json) and [kernel log](../results/chain-formal.txt) cover Lean 4.33.1, all 2,065 named axiom sets and fresh kernel replay over 289 modules. We compared all 662 input hashes with that revision. The 301 formal files excluding the reader guide still match the article tree. The three check scripts match as well. The 45 infrastructure tests and E001 passed. E002 timing was unscheduled.

[Publication checks](../notes/publication.md) · [Checksums](../results/publication.json) · [Reproduce](../docs/reproduction.md)
