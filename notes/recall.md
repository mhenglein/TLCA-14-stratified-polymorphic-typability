# Returning to the same binding

13 December 2026 · [#180](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/180) · [Call observations](grow.md)

## Route before proof

Fix n and select one redex (λp.M) S. Suppose the observation bound is at least n+j and there is a call with j+1 arguments. At its own position replace just its head by S lifted across all intervening binders, then reduce. The arguments still point to the original p. Count every abstraction and left application edge on the path to the head variable. If that variable still points to p, the number of applications must be at least j+1 plus the number of abstractions. Otherwise the call loses more arrows than the path can recover. Allow any finite reductions.

Check this against D Pₙ, D I and a passing return at equality. Use the substituted position under a second binder too. The test may inspect any occurrence. Returning to a different binder proves nothing. No completeness assumption.

## Checked result

[Back and Visit](../formal/FrontierResearch/RecallPath.lean) implement this test. Write L for the number of arrows along the result of p's type. The chosen call has z=j+1 arguments and the observation bound is at least n+j. By [#179](grow.md), the expression with its head replaced has a derivation whose result length is exactly L−z, taken before any final generalization or instantiation. After the chosen reductions this length still suffices. Along the path to p, every lambda adds one, every application loses one and quantifier rules can only increase the length. Hence L+l ≤ L−z+a for l lambdas and a applications. A violation refutes membership without knowing L. The path need not be in a normal form. The proof uses the same pruning argument as #179 to preserve lengths through each step.

For Pₘ = λx₁…xₘ.x₁ and d ≥ 0 the [exact family](../formal/FrontierResearch/RecallExact.lean) is (λp.p (p I^d)) Pₘ, where the inner p takes d identities. At any n ≥ 2 this passes iff m < n or m ≤ d. The test finds a violation exactly on the complement.

* If m ≥ n and d < m, inspect the outer call. After one contraction, m−1 unused lambdas surround the inner call. The path still reaches p with only d applications. This includes D Pₙ, missed by the earlier path test to the loop.
* If d ≥ m, give p the type with m consecutive inputs P and result P, where P = ∀a.a→a. The inner call reaches P after m inputs, and I can be applied again by opening P at P at cost two. The outer call takes this result.
* If m < n, the first projection can quantify over the shared type of its first input and final result at level m+1. Each remaining input has its own quantifier immediately before its arrow, openable at an identity type at level two. The inner p with zero arguments keeps its entire type. Otherwise instantiate at P, consume identities, and in either case open the outer occurrence at the inner result type.

[Controls](../formal/FrontierResearch/RecallControls.lean) exercise equality, the level boundary and a return under a second binder. For n ≥ 2 the loop D D fails and the test at its root stays silent. D is already normal with only one leading lambda, so the first observation can never start. This family theorem and rejection test leave #111 open.

Lean 4.33.1 compiled all three modules with the isolated dependencies. All 16 named axiom queries returned subsets of the permitted three. Aggregate replay and independent review follow separately.
