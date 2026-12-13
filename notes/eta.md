# Sharing an eta expansion

13 December 2026 · [issue 23](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/23) · Codex TLCA-14-eta · base e667692ab89b68fd4662137c0c46762eebc38c90

## Failed estimate and plan

For Eₖ = λx.λz₁…zₖ.x z₁ … zₖ, an initial estimate for positive k was max(3,k+1). It used F(a,c) = a → b → … → b → c (k inputs) and quantified a and c in F → F. The variable c has level k+2 because of the additional outer arrow. Also there is no general reason for all derivations of Eₖ to have identical domain and codomain.

Test k+2 instead. Count arrows by following right children and skipping quantifiers. If an input of type X is called k times and the result returned under k lambdas, the resulting type Y has at least as many right arrows as X. If X ends in a free atom, X already has k right arrows. Otherwise the terminal reference is bound inside X. Either alternative keeps the right length of X fixed during any permitted opening at order ≤ k+1 in the whole type X → Y. Thus the first copy cannot receive a second copy with at least one more arrow. Normalize only the outer D redex to expose a common assumption. For the upper bound repair the two-atom construction. Separately verify the reduction and test k = 0,1,2.

## Result

Write D = λx.x x. The [cost theorem](../formal/FrontierResearch/Eta.lean) and [reduction theorem](../formal/FrontierResearch/EtaRun.lean) agree for every k ≥ 0. The least order of D Eₖ equals the length k+2 of its unique complete strong beta reduction. The endpoint is Eₖ. The first three cases cost 2, 3 and 4. Equality is special to this family. [C008](../research/claims/C008.md) already precludes a general length test.

### Lower bound for arbitrary arguments

The [obstruction](../formal/FrontierResearch/Spine.lean) applies more generally. Take any abstraction A = λx.λz₁…zₖ.x M₁ … Mₖ. The arguments Mᵢ are unrestricted. If a body T contains a direct self-call y y of its parameter y, even under other binders, then (λy.T) A cannot have order k+1 or less.

Count the arrows on the right spine of a type, skipping quantifiers, and write r for this number. An opening can only increase r. Closing an atom preserves r. In a typing of the body of A with x assigned X, each application to an argument decreases the length by at most one and each leading lambda increases it by one. Thus at the abstraction rule the resulting type X → Y satisfies r(X) ≤ r(Y). This calculation tolerates all intermediate generalizations and openings.

If X ends in a free atom, its last atom cannot be generalized while x is in the context. No opening can change this endpoint. Induct along the k applications. Each consumes one arrow, leaving the same final atom. Hence r(X) ≥ k. Otherwise, since X is locally closed, the last reference is bound inside X.

This gives an invariant of all types assigned to A at order k+1. Skip leading quantifiers and look at X → Y. The length r(X) is smaller than the length of the whole type. Also either r(X) ≥ k or the last leaf of X is internally bound. Generalization preserves these facts. An opening that increases r(X) must reach the final leaf of X. In the long case this requires level at least 1+1+r(X) ≥ k+2, counting the outer arrow and the leaf. In the internal case it cannot reach that leaf at all. Thus r(X) stays fixed, while r(Y) cannot decrease.

Use the existing normalization lemma to expose the abstraction rule for λy.T at the outer application. Both premises use the same pruned domain B. More explicitly, normalize the function at its arrow type and the argument at its domain. An abstraction begins with an arrow, so its final normalized block has no openings. It ends at an arrow, so it has no closings either. The argument has the invariant at B. At every use of y its first-domain length remains fixed, strictly below r(B), whereas its total length can only grow from r(B). At y y the first quantity must equal the second. This contradiction proves the lower bound at k+1. Monotonicity excludes all smaller orders.

### Matching upper bound on Eₖ

At k = 0 use D I. For k ≥ 1 fix b. Write bʲ → C for j successive b-domains followed by C. Put F(a,c) = a → bᵏ⁻¹ → c and S = ∀a.∀c.(F(a,c) → F(a,c)). The eta expansion takes each argument in order and returns the result. It therefore has type S. The openings cost at most k+2, including the final c. Set X = bᵏ → b. In y y with y at S, instantiate the right occurrence with (b,b), producing X → X. Instantiate the left with (X,b → b). Now F(X,b → b) = X → X, so the left copy accepts the right one. The [formal construction](../formal/FrontierResearch/Eta.lean) indexes this positive case by k−1.

### Reduction

Write expand(j,f) for the eta expansion of f by j fresh arguments. The first two contractions give Eₖ Eₖ and expand(k,Eₖ). Each is the only step at that stage because the arguments and bodies before contraction are normal. For any normal f with at least j leading lambdas, expand(j,f) reduces in exactly j further steps to f. At j+1 write f = λv.B. Under the first new lambda the subterm (λv.B) applied to the new variable contracts to B with the indices adjusted. All other pending arguments are distinct variables. Hence it is the only redex and produces a lambda over expand(j,B). Continue by induction. [Chain](../formal/FrontierResearch/EtaRun.lean) requires uniqueness of both the contraction address and its result at every step, and normality at the end.
