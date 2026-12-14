# A bound on how many inputs can be ignored

14 December 2026 · [#234](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/234) · Codex TLCA-14-reserve · [base](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/4c912fb9adf6d752df3e910fb28a187c2344345f)

## Test and route

In [the list problem](../paper/span.tex), use a lower bound on the number of pending inputs. Give a slot zero, add one at each unused lambda, and give a literal call i A exactly k if its height is the height of A plus k+1. Every other call may only consume an existing unit. Track heights separately, by adding one for an unused lambda and subtracting one for an application on its left.

1. A copy can change the actual number of unused inputs. Prove that the lower bound and height are preserved. Check copying into the input of a donor itself, and replacement under binders.
2. Account for any reduction with some leaves supplied. On trees erase a delay in operator position or expand i A to k delays around A. Show every raw step admits such a description, including when the two operands were both partially supplied. Prove there is no tree site inside the supplied projection.
3. The bound may increase in a reduction. Prove that it never decreases at corresponding roots. Check k=0. Extract all sites from all reducts and prove balance for every interleaving in G+.
4. Test whether this applies to the proposed three calls in [#233](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/233). Balance is necessary for typability. The present aim is only a sufficient condition for balance.

## Result and scope

[The bound suffices for balance](../formal/FrontierResearch/ReserveList.lean). There is no normality assumption on entries or bound on the number of observations. There is no minimum height assumption for this implication. The height is used only as a potential for signed edges.

[Copies](../formal/FrontierResearch/ReserveCopy.lean) use the literal donor equation and preserve the guaranteed count. [The two tree steps](../formal/FrontierResearch/ReserveAction.lean) preserve heights and can increase the count. [Raw steps](../formal/FrontierResearch/ReserveSim.lean) lift even when both operands have already been supplied, by transporting the shifted body on deletion of a binder. A [site](../formal/FrontierResearch/ReserveSite.lean) can never end inside the projection itself because its unique leaf is bound internally.

The first local assembly used the earlier constructor named start from the pre-integration build of RevealOpen. It failed on the released constructor see. Rebuilt the seven modules using the dependencies of the merged proof revision. The result uses the released closure directly. Targeted Lean and 27 theorem inventories passed. Check in the complete import graph before release. [Five examples](../research/claims/C102.md) now show that the bound can hold even when the supplied block fails.

## Integration

[Result and limits](../research/approaches/A032.md) · [Proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/e8ed81a8d58a8f17256a9095a18dce220eadc00d) · [Checks and readers](../reviews/overlap.md) · [Release #237](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/237)
