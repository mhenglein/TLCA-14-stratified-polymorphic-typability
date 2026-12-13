# Saving a trailing argument using the supplier

13 December 2026 · [Investigation #175](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/175) · [Earlier guard](prefix.md)

## Route before formalization

Choose a nonempty block of r inputs, k additional places, an order n ≥ 2 and a supplier with at least r+k+1 leading lambdas. Test n ≤ k+2. Keep the simultaneous choice on the original body and the free-slot convention of #167. No new type information may be used in the operation.

1. Prove that opening a quantifier of level at most d+1 cannot change the entire result below d arrows when another arrow still follows. The endpoint is an arrow, so an occurrence there would need level at least d+2. Test d=0.
2. Compare independent openings at all r applications and use the earlier mirror proof for k further arguments. Preserve the earlier arity-only equality case and its sharpness examples.
3. Apply this to the two calls of #168 at k=n−2, leaving the last identity pending. Test zero holes at two with both a free slot and the loop. Try one fewer hole at every n ≥ 3, with enough lambdas left. A failing term must be proved to fail independently.
4. Separately test whether the old path language can reach the hidden input by repeated, unbounded-width transfers. Neither that language nor its extension is assumed complete on arbitrary terms.

## First checked result

The [agreement lemma](../formal/FrontierResearch/LastSlotAgreement.lean) uses the previous agreement twice on the inputs before the last application. One use gives agreement after ignoring k+1 domains. The other proves that both types have at least k+2 arrows. At the last application only, independent openings can reach one level farther. The term at that boundary must still be an arrow. Its children cost at least one more.

The [common proof](../formal/FrontierResearch/PrefixStep.lean) uses a natural spare count, with preservation proved only for zero or one. Zero is exactly the original rule, including the order and arity tests. [The new step](../formal/FrontierResearch/LastSlotExact.lean) uses one. The previously proved transfers and counterexamples keep their statements. In particular the older counterexamples have no spare lambda.

For all j,k, all open or closed M and 2 ≤ n ≤ k+2, H with j+1 common initial identities and k ignored places passes iff M passes. One transfer followed by the same reductions and descents as in #168 suffices for the forward implication. The reverse proof never required the order upper bound. The zero-hole test includes the free variable with index four and D D. The previous width theorem is about the original operations only.

Lean 4.33.1 compiled the two new modules, both refactored modules and all 14 affected users through SquarePathExact in an isolated dependency directory. The 18 targeted axiom queries yielded subsets of the permitted three. A Boolean spare parameter initially blocked arithmetic simplification in UsedRun. Using the two natural numbers with an explicit bound leaves every existing client unchanged. Full replay, independent review and the stronger sharpness tests remain separate.
