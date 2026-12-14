# Copying and return to a binding

14 December 2026 · [Paper](../output/pdf/guard.pdf) · [LaTeX](../paper/guard.tex) · [Combined Lean revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/fe1bebf331dff7fea168d04c394fc9c02b2899e2) · [Release](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/182)

Three Codex readers reviewed the mathematics independently. They did no builds or edits. Their readings and the integrator's checks have distinct scopes. The reference system is the [displayed problem](https://tlca.di.unito.it/opltlca/opltlcasu21.html). The [journal record](https://api.crossref.org/works/10.1006%2Finco.1994.1015) gives volume 109 and a different title from the list. We checked the metadata only. This leaves the comparison with the journal text open.

## Copying

The [threshold reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/178) checked [3ce3264](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/3ce326496d8377329190ee88ea6bce3b20f30e36). For r copied arguments, k erased arguments and exact initial arity m, the conditions are k ≥ n−2 and m ≥ r+n−1. The reader reconstructed sufficiency by factoring through n−2 erasures. The proof takes the source from the original body even when the two paths overlap. For necessity, shortening the visible prefix preserves the old example by inserting a redex. Both families force an occurrence of Ω after the change.

The checks included safety at n=2, r=1, m=2 with zero and nine erasures, failure at m=1, and failure at n=3, r=1, k=0 even at m=12. The reader found no mathematical objection. The counterexamples use a free variable. They disprove universal forward preservation over all terms. They make no assertion that each such move fails, or that the same necessity holds for a closed-only class.

## Observations

The [source reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/181) checked the original statement, [70f6191](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/70f6191152b221e62c4eaed0db8a561618c5356a) and the article. Pruning preserves the result path length, and the argument counts stop just after application. The comparison under reduction needs only a proof preserving these lengths. A probe uses an arbitrary finite reduction. There is no termination assertion about enumerating probes. On a return, only lambda bodies and function children lead to the same binder. The reader recovered the inequality including equality, both directions for the projection example, and silence at Ω.

The reader asked us to give absence precedence over the arrow clause. The revision does so. The reader initially queried whether the longer interval for the construction with an arbitrary input had been checked. The earlier theorem ends at k+1. The reader withdrew the objection after finding [LastSlot.exactAt](../formal/FrontierResearch/LastSlotExact.lean#L25) through k+2. The table now links that statement and its term directly.

## Paper first

The [paper reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/183) worked from the original and the manuscript alone. In the first draft (Git blob 76fb0ab9966ee9d5f8da879450eac9681b2012d3) the reader recovered both counts in the universal safety condition, the return with one input, m−1 lambdas and d applications, and the projection level m+1. The reader requested a precise universal quantifier, an explicit invariant at two distances, the proof for Ω, a fuller account of splitting applications and a declaration table.

The reader initially suspected an extra lambda in the probe example. Here Q = λu.D already has two lambdas. With h more the arity is h+2, so one input certifies h+3 under the proposed weakened rule. The counterexample needs only h+2. The reader confirmed this arithmetic in the next draft (Git blob 77dc3388b040ba1085cb89e6aa83c045a351b9ab), and found the Ω argument still too compressed.

The final article (Git blob e52affddef7ac800f68f528f2f1133d862e785d9) gives the induction on the left path and proves that an opening must replace its terminal occurrence. This also excludes a free terminal variable, which no opening could replace. The reader reconstructed the contradiction and reported no outstanding mathematical objection. The reader suggested stating the free case separately. It follows directly from that replacement step.

## Verification

One Lean worker ran `python3 scripts/reproduce.py --formal --output <fresh-directory>` against a clean checkout of [fe1bebf](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/fe1bebf331dff7fea168d04c394fc9c02b2899e2). The [manifest](../results/guard-check.json) and [kernel log](../results/guard-formal.txt) cover Lean 4.33.1, 1,986 exact axiom sets, 275 modules and fresh kernel replay. All source hashes match the proof revision. The 287 files under formal apart from formal/README.md retain those contents in the article release. The 45 infrastructure tests and E001 passed. E002 timing was not scheduled. The earlier interrupted run supplies no evidence.

[Publication checks](../notes/publication.md) · [Checksums](../results/publication.json) · [Reproduce](../docs/reproduction.md)
