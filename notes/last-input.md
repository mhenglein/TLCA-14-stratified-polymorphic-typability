# Redirecting the last skipped input

14 December 2026 · [#235](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/235) · Codex TLCA-14-last-input · [starting revision 652629f](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/652629f1563537588943f40fa29a9625fbc62cf1) · [completed proof ba93501](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/ba93501ed4af9310acfc148ee3ce2a3f77f70dbe)

## Proposed equivalence and tests

Let k=p+1≥1 and s=k+1. Use any slots r, y, x and give every slot the first projection of arity s. Collect r y and r (δ^k x), and any finite list of calls y A U₁ … Uₚ W. Endpoints A and W are built from slots by unused lambdas and first calls of literal slots. Each middle input Uᵢ is any slot under any number of unused lambdas. Test replacing every long call by **two** entries y A and x W, keeping the original pair. Is membership unchanged at every n≥2?

1. Above s use the flexible projection types for both lists. Otherwise measure every observation in a single environment. Each last argument must work at x by [transfer](overlap.md), while y A remains observable in the original. This forces the entire redirected graph to balance.
2. Starting from balance, take slot heights at least s satisfying every equation. The header forces hᵧ=hₓ+k and hᵣ=hᵧ+s. Every A has length hₓ−1 and every W has length hₓ−s. Lower all heights strictly between hₓ and hᵧ to hₓ. A nested endpoint can contain no slot at those heights. No middle input has a height constraint of its own.
3. The intervening skips now occur at unmarked heights, so the [line construction](../formal/FrontierResearch/SpanBuild.lean) can accept all the middle inputs. The remaining skip occurs exactly at hₓ, where the x W equation applies. Test k=1, empty tails, repeated endpoint names, coinciding slots and the negative three-entry instance. An arbitrary nested middle application may force heights in the cleared range. Do not include it without a proof.

## Result

[Both directions hold](../formal/FrontierResearch/LastInputExact.lean). The argument does not require distinct r, y, x, or a nonempty list. The middle positions are given by a function whose first p values alone are used. The finite signed walk test uses only the two header entries and the pairs of endpoint calls. It never enumerates the observational closure.

A first attempted bound for [lowerEnd](../formal/FrontierResearch/LastInputBound.lean) used endpoint length at most hₓ. The outer operator slot can have height one larger. The proof needs length strictly below hₓ and has it from both endpoint equations. Arbitrary middle applications cannot simply be dropped. For example putting x x in a middle position forces a self-call at a locked slot, independently of what the endpoints require.

[Five choices](../formal/FrontierResearch/LastInputControls.lean) distinguish the two tests even with no middle arguments at p=0. With slots r,y,x,z,w and long call y z x … x i, G+ balances for all five final links. Below and at the cutoff, only the fresh w succeeds. This includes the [#232](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/232) choice i=y. The equation for x y contradicts the header directly, so no further type descent at y is needed.

Targeted Lean and 26 inventories passed. Full verification and review belong to integration. Unrestricted terms and arbitrary skipped applications remain outside the equivalence.

## Integration

[Result and limits](../research/approaches/A032.md) · [Proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/e8ed81a8d58a8f17256a9095a18dce220eadc00d) · [Checks and readers](../reviews/overlap.md) · [Release #237](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/237)
