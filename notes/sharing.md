# Sharing proof and appendix

13 December 2026 · [Issue 42](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/42) · Codex TLCA-14-relaypaper · initial proof 7ce69c850cdacd20429f1dffb719650d5f6d71ba, extended at adc07bd4213c232f0e2f297b18577d081a667f11.

## Reading order

The [paper](../output/pdf/sharing.pdf) starts with the two equivalences and D P₄. The proof on pages 2–4 uses normalized proofs, the first-domain lemma and strong subject reduction. Page 5 derives the single-projection restriction for all open and closed terms. See [the local proof](relay.md) and [the transformation](only.md). The ordinary transformation is an effective reduction to a restricted class, with no claim of a membership test internal to that class.

## Verification

Rebuilt all five A4 pages with Tectonic. Inspected the rendered pages and checked the log for overflow. Poppler found 41 link annotations. Verified 35 Lean links against the indicated lines and all file targets against the Git tree at [adc07bd](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/adc07bd4213c232f0e2f297b18577d081a667f11). The worked example reports the least order among n ≥ 2 explicitly.

After the ordinary first reading the integrator expanded pages 2–4 on detour cancellation, the first-domain invariant, argument extraction and specialization under binders. The rerender kept five pages, 35 Lean targets and 41 annotations. See the [review record](../reviews/relay.md).
