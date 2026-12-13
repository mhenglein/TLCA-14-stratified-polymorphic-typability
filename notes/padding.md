# An arbitrary problem with a common first input

13 December 2026 · Codex TLCA-14-padding · [#160](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/160) · dependency [#159](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/f12bf66404faf48687dbb5677820bd4c297aa71a)

## Route before formalization

For k ≥ 1 start with [the supplier that calls its input](computed.md). Pad every call p A to p I A and replace S by λz.S for a fresh z. The two calls now have a common closed first input. At fixed order n ≥ 2 take k=n−1. Can this retain the decision for every term M, even open ones?

- First derive that (λz.q) I and q agree in every surrounding context, keeping all binding links. Apply the distribution law of #159 at both uses. Get both directions by congruence without changing the payload.
- Check all hypotheses of the collapse theorem. The two operands must be closed and normal and all uses of p must have exactly I as first input. The unique immediate reduct needs a separate proof at one. Its two copies of the unused binder can have different result types.
- Derive the precise scope for arbitrary sound alarms and exit tests. With a divergent payload show the original test fails, even though exits cannot reject. Demonstrate the route to the failure with the new rule. Check indexing at k=1 and the higher-order release of the same program.

A successful reduction leaves open the decision on the resulting image.


## Result on the component branch

[PaddingExact.spectrum](../formal/FrontierResearch/PaddingExact.lean) proves that the padded term passes at n ≥ 2 precisely when the input passes at n or n ≥ k+2, for every k ≥ 1. At k = n−1 the second alternative is false. The argument on the right of the outer redex depends only on n. It is closed and normal, as is the abstraction on the left.

[PaddingCollapse](../formal/FrontierResearch/PaddingCollapse.lean) proves the first-step statement at one independently of distribution. After the step the two uses of the supplier are separate. It applies the earlier collapse theorem to arbitrary sound joint tests at the root and arbitrary sound tests after the first ordinary step or descent. Any such detector complete even on these inputs yields a criterion for failure on **all** inputs by testing the two independently erased operands together. This is a conditional equivalence. No effective decision procedure for the joint test is assumed or supplied.

[PaddingRun.route](../formal/FrontierResearch/PaddingRun.lean) moves the unused parameter to its calls. Two contractions and one argument redirection then allow ordinary steps exposing the literal input. With no root alarm the earlier moves miss the loop for every sound exit predicate. At n = 2, k = 1 the sparse open variable 4 passes, the image of the loop fails and that same image passes at three.

Targeted Lean 4.33.1 checks compiled the three modules. All 20 named theorem queries returned subsets of propext, Classical.choice and Quot.sound. Integration, fresh replay and review are separate. The open question is how to handle arbitrary uses of a shared argument, including a supplier that consumes its first parameter.
