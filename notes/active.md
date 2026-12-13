# Testing every normal abstraction at order two

13 December 2026 · Codex TLCA-14-order2 · [issue 17](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/17) · base 30bc6b7d01f11599f0c5e6f42b4c8b7a4be5f198

## Route before proof

For a normal abstraction A = λx.M, does D A belong to order two exactly when the root reduct of A A is normal and the arity test gives two? Prove that any call to x in M precludes sharing at order two. A free atom at depth one in the domain makes it a leaf under vacuous binders. Such an assumption cannot be used as a function. Every other atom lies too deep for the order-two opening needed by D. Use the lock lemma of C006. Separately prove that substituting a normal term where x is never called creates no redex. Combine with the two-step theorem. Check a longer terminating computation and capture under binders. No converse for arbitrary orders follows from this test.

## Result

[normalTwo](../formal/FrontierResearch/Active.lean) proves the test for every beta-normal abstraction A, including open ones. Form the unique root reduct Z of A A. Reject if any redex remains. Otherwise use the [two-step formula](passive.md) and accept if its cost is two. Equivalently accept if Z is normal and either h(A) = 1 or h(Z) < h(A).

For necessity, suppose the slot x gets called in M. In a typing of M let B be the assumption for x. A free atom at depth one in B would force B to be that atom under zero or more vacuous universal quantifiers. A variable with that assumption could never acquire an arrow. Generalization cannot bind the atom because it is in the context. An opening removes only a vacuous quantifier. Projecting through the derivation to the call contradicts this. Hence every free atom occurring in B has depth at least two there, so at least three in B → C. By the [return invariant](../formal/FrontierResearch/Return.lean), this locks the first domain against any level-two opening, even after further generalizations and instantiations. But [a shared self-call](../formal/FrontierResearch/Uses.lean) requires an unlocked domain. This proves the stronger barrier in callsExcluded for an arbitrary outer body containing a self-call, even if M is reducible.

So the input is never called. Substituting the normal A in the normal M then preserves normality. Induct on M. At each application the left child cannot become a lambda, since it was neither a lambda nor the replaced slot. Under a lambda lift the substitution, shifting its images by one. This proves necessity. Sufficiency follows immediately from the two-step formula.

### Why order three is different

For E = λx.λz.x z, the run D E → E E → λz.E z → E has one extra step. Order two fails by the call barrier. Write U(B) = B → B. E admits S = ∀a.U(U(a)). A variable at S can supply both U(U(U(a))) and U(U(a)) by openings of cost three, so the first copy can take the second as input. The formal controls etaRun and etaOrder check the steps and the exact threshold. This also distinguishes D I from D E despite E being an eta expansion of I.

The test assumes a normal abstraction. It does not decide arbitrary terms at order two or longer self-application runs at higher orders.
