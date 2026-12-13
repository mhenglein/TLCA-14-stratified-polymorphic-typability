# A reduction can certify a longer transfer

13 December 2026 · [#179](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/179) · [Static rule](transferbound.md)

## Route before proof

Fix n ≥ 2. Use only the original tree, explicit binding links and finite strong beta steps. Under (λp.M) S inspect one occurrence p A in M. In that occurrence's own context replace only the chosen head by the shifted S. A may contain other uses of p. Retain those as references to the old binder. Test whether the application can expose d lambdas. Assume S starts with at least n lambdas. Test a copy of r arguments followed by l holes with n ≤ l+2 and r+l+1 ≤ d+1. The inspection, source and target may overlap.

In any typing of S its result path then has at least n arrows, so opening its leading prefix cannot change this length. After the first application the old length is exactly one plus the length available in the application result before terminal quantifier rules. Show this length bounds the leading lambdas of every strong reduct by pruning and subject reduction. The transfer proof for one spare lambda now has the bound it needs, without requiring r+l+1 lambdas in S itself. Use a single proof above the changed redex in arbitrary contexts. Compare with a low-arity counterexample and an input on which the static bound cannot suffice. No completeness claim.

## Result

[Bound](../formal/FrontierResearch/GrowProbe.lean) allows a finite chain. Initially count the lambdas exposed by any reduction of S. After certifying at least n+j, inspect any actual call to p with j+1 inputs in the original body. Replace its head alone by the weakened supplier. Keep every argument with the same links, even references to p. Reduce this expression and add j+1 to the number of exposed lambdas. This gives another bound. The observations and sites are choices on the untyped terms. The proof uses no simulated machine, assumed termination or derivation in the definition.

[Length](../formal/FrontierResearch/GrowLength.lean) records the exact drop by one at every application of this prefix, allowing independent openings. In the proof, normalize before each reduction. Pruning may change the context and result, but leaves all result path lengths unchanged. A leading lambda therefore supplies one unconditional unit. [Transfer](../formal/FrontierResearch/GrowStep.lean) uses a certified r+k+1 in place of the static arity test for a copy of r followed by k holes. It preserves membership at every positive order with n ≤ k+2.

[Controls](../formal/FrontierResearch/GrowControl.lean) include a sharp failure for weakening the first test to n−1. At n=k+2, supplying Q = λa.D to the projection with k ignored arguments appears to certify enough positions for the unsafe copy from #167, even though it changes a member to a nonmember. Conversely with n starting lambdas a call to Pₙ on Pₙ exposes 2n−1 lambdas, certifying 2n. The latter term is a control for the bound, not yet a two-site example.

All four modules compiled with Lean 4.33.1 in the isolated scratch dependency directory. Thirteen named checks returned subsets of the permitted axioms. No independent review or aggregate replay yet. The remaining question is what the operator can certify when the same binding is returned at the head and whether direct tests can use such returns.
