# The order threshold for shared projections

15 December 2026 · [#269](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/269) · [#267](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/267) · [#111](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/111)

The [first draft](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/a8394c065cd14c8a3b2c4f67d2ae6eb91e8e865d) and [boundary checkpoint](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/8ca705a34afcaae1ed2190abc2b6150e97789d9f) were integrated together on [the reviewed base](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/30db25a78eab2fd31d4beec67cd19e93fe8fb3d2). [Argument for inlining](small-calls.md) · [Sharpness](../research/claims/C129.md)

For a projection Pₛ returning the first of s inputs, [SmallCalls.exact](../formal/FrontierResearch/SmallCallsExact.lean#L19) inlines it in every context at n>s if each occurrence has at least max(1,s−1) immediate arguments. The rewrite retains all skipped inputs. Two families test the order boundary. Take I = λx.x and D = λx.x x. A superscript on I counts successive arguments.

- [SmallBoundary.sharp](../formal/FrontierResearch/SmallBoundaryEdge.lean#L51) uses s=j+2 and (λp.p (p I^(s−1)) I^(s−2)) Pₛ. Both occurrences receive s−1 arguments. The inlined term passes at every order. The original passes exactly above s. Removing the outer trailing arguments in the proof recovers [C066](../research/claims/C066.md).
- [SmallBoundary.sharpFull](../formal/FrontierResearch/SmallBoundaryFull.lean#L61) uses s=k+1, n≥2, and (λp.f (p Pₛ I^(s−1)) (D (p I I^(s−1)))) Pₛ with free f. Both occurrences are fully applied. The inlined term passes. At n≤s exchanging the first inputs exposes D Pₛ, which fails. Again the original passes exactly above s.

The eight original files contributed 39 theorems. The [guard check](../formal/FrontierResearch/SmallCallsGuard.lean#L95) adds 11. See the [review](../reviews/inline.md) and [combined verification](../docs/reproduction.md#inlining-a-shared-projection).

[#266](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/266) still needs a proof for moving skipped inputs to separate entries under the same shared bindings. The cases with fewer arguments and general suppliers remain open. Neither example excludes other operations on full binding links.
