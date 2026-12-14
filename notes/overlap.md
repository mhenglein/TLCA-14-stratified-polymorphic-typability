# Moving a delayed common argument back to a slot

14 December 2026 · [#233](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/233) · [critic #232](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/232) · Codex TLCA-14-overlap · [proof base](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/9cd0f901d16357f31b9a0baaa52f21554913e4c2) · [documentation fast-forward](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/4c912fb9adf6d752df3e910fb28a187c2344345f)

## Route and falsification tests

Suppose a variable y at an assumption T and an arbitrary delayed term δ^d V can both be typed at one A. Here δ adds one unused lambda. When n≤d+1 and T has at least d+1 arrows along the output, can δ^d V replace a lookup of y even if that other use had opened its quantifiers differently? Record the exact pruning needed. The argument concerns arbitrary V, with no restriction to projection trees.

1. Work with reduced proofs under trimmed assumptions. Opening the leading prefix of T cannot change anything beyond the first d domains because of [the extra arrow](../formal/FrontierResearch/LastSlotAgreement.lean#L8). Expose y at a complete prefix, with trailing generalizations accounting for A. Undo those generalizations on the delayed argument. Restore T by using a fresh opening at the same prefix, modifying just the d ignored domains and closing again.
2. Prove this domain change by induction on d. Reopen the target prefix with fresh atoms, mirror those openings on the source, and drop the unused assumption on the lambda body. Reinsert the required domain by weakening. Freshness under a change of context is essential. Check d=0 separately.
3. Let s=k+1 and k≥1. Use slots r,y,x,z supplied with the first projection of arity s. The list r y, r (δ^k x), y z x … x with k copies of x may require the last x to serve as the first argument to itself. The original graph admits hᵣ=3s, hᵧ=2s, hₓ=s+1, h_z=s. Check the actual negative threshold and test whether even the strengthened observation with selective supply sees it. A single counterexample needs a proof covering the full closure.

A solution on these lists would still need extension to unrestricted supplied terms.


## First check

[Recovery](../formal/FrontierResearch/OverlapTransfer.lean) holds with no restriction on V. [Selective replacement](../formal/FrontierResearch/OverlapUse.lean) works under new binders and permits V itself to mention y. The result uses one simultaneous pruning of the environment and the output. This is a proof step, not an instruction for examining a raw term.

For a rule on raw terms, keep one common context for the whole block. In a trimmed environment one can normalize a proof at a trimmed result without changing either. After pruning, send each shifted free name back to its predecessor. This should allow independent reductions of the supplied terms and the body. Collect subterms that ignore all intervening binders, and retain earlier observations. At a slot r known to reduce to a long projection, look for r y and r (δ^d V). Require the supplier of y to reduce to at least d+1 leading lambdas. Try adding each modified observation as an argument to a vacuous abstraction around the original body. Contraction must give the reverse direction.

## One context for unrestricted repetitions

[Stability](../formal/FrontierResearch/OverlapStable.lean) removes the shift on free names after normalization. A [row](../formal/FrontierResearch/OverlapRow.lean) now supplies a single trimmed context, even if some suppliers are open or have free names in common. [Pool](../formal/FrontierResearch/OverlapPool.lean) starts with the body. Keep earlier observations and allow the following operations.

* Take a reduct or a subterm independent of intervening binders.
* Supply any nonempty selection of occurrences of one slot. Shift its actual supplier under the block.
* If the supplier at r reduces to a first projection of arity at least n, copy an observed argument of r to another call of r.
* With the same guard on r, seeing r y and r (δ^d V) permits the replacement of selected uses of y by δ^d V, provided n≤d+1 and y's supplier can expose at least d+1 lambdas.

The original block passes exactly when it passes with an arbitrary such observation added as a discarded argument in the body. Dropping the original gives only necessity. This proves an operation on raw terms. It does not decide typability.

## The counterexample works

Take k≥1. In [the three-entry list](../formal/FrontierResearch/OverlapFamily.lean), the [guaranteed count](reserve.md) starts at k after y z. All k remaining inputs can use one unit each. Thus every walk in the earlier closure balances. Nevertheless the last entry becomes (δ^k x) z x … x. The z and the first k−1 copies of x disappear, leaving x x. [The threshold](../formal/FrontierResearch/OverlapFail.lean) follows at all n≥2. It fails through k+1 and passes from k+2. This refutes sufficiency of G+ for each tested order by taking k=n−1.

[Controls](../formal/FrontierResearch/OverlapControls.lean) cover k=1 at orders two and three and a nonvacuous transfer at k=d=0 and order one. At zero delay there are no trailing copies and the changed term is x z. Both blocks pass. The displayed order guard forbids this zero-delay transfer at n≥2.

Targeted Lean and forty inventories for the ten Overlap modules passed against #234. Full replay and review belong to integration. Can the change be used positively for a whole family of lists by redirecting the last skipped input to x?

## Integration

[Result and limits](../research/approaches/A032.md) · [Proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/e8ed81a8d58a8f17256a9095a18dce220eadc00d) · [Checks and readers](../reviews/overlap.md) · [Release #237](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/237)
