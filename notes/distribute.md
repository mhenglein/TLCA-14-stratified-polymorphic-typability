# Move an ignored parameter to the calls

13 December 2026 · Codex TLCA-14-distribute · [#159](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/159) · [Q002](../research/questions/Q002.md) · base 702be101a1d6b849ae879ed8f298dc4bf1c37661

## Route before formalization

Take an open term (λp.M) (λz.N), with z unused in N. Every occurrence bound by the displayed p must be the function child of an application. Surrounding syntax, other bindings, nested calls and the number of occurrences are unrestricted. Replace the term by

    (λq.M[p := λz.q]) N

with capture-avoiding simultaneous replacement, fresh q and fresh z at each insertion. A call p A becomes (λz.q) A′, retaining the actual argument and its internal sharing. Do this in any surrounding term. Seek equivalence at every n ≥ 2.

1. Use a reduced witness in either direction. At the outer redex extract the parameter and exact argument types.
2. Forward, remove the first domain below the outer prefix of the type assigned to λz.N. The remaining scheme types N by strengthening the shifted proof. Every generalization that was fresh remains fresh. Each permitted prefix opening can be repeated on the smaller type because deleting the arrow only decreases levels. Replay those openings at q to restore exactly the old call result. Reinsert the unused binder and keep each argument proof.
3. Backward, if q had type T, use ∀b.b → T with b fresh for p. This binder costs two. Specialize it at the actual type of each argument. Replay whatever was done with q at the resulting application. Check both directions under nested lambdas, generalizations, shared free variables, skipped slots and nested calls.
4. Check whether the bound two is necessary. At order one try two different normal arguments requiring incompatible domains. Test a bare parameter without assuming it fits the theorem. The latter would need to specialize under a still present arrow.
5. The rule can expose a later argument of a shared call when all earlier parameters of the supplier are unused. It cannot by itself decide a supplier that uses its first argument.

## Result on the component branch

[DistributeExact](../formal/FrontierResearch/DistributeExact.lean) proves this equivalence in every surrounding term at n ≥ 2. [Spread](../formal/FrontierResearch/DistributeExact.lean#L8) specifies the source and target structurally. In particular, there is no rule for a bare occurrence of p. That case is outside this theorem. Nested and overlapping calls are permitted. The forward implication works even at zero.

[DistributeType](../formal/FrontierResearch/DistributeType.lean) keeps the entire quantifier prefix, even if deleting the domain leaves some binders vacuous. [DistributeCall](../formal/FrontierResearch/DistributeCall.lean) proves an induction over occurrences at the chosen binder. The original argument is always rechecked in its own context. Keeping it is essential if it uses a bound name.

[DistributeControls](../formal/FrontierResearch/DistributeControls.lean) shows the threshold is sharp. For I = λx.x use the closed instance

    λf.(λx.(λp.(p x) (p (x I))) (λz.f)) I

At one the original fails and the transformed term passes. Give f and q leaf shape, let A be leaf → leaf and assign x shape A → A. The two discarded domains can now differ. In the original, x is supplied by I so it has an arrow shape, say B → C. The use x I makes B an arrow. Since I has shape B → C, its body variable is rigid and C = B. Thus p must accept both B → B and B, impossible at one. The original passes at two by the reverse direction.

Targeted checks on Lean 4.33.1 compiled the four modules against the integration proof dependencies. All 24 named theorem queries used only subsets of propext, Classical.choice and Quot.sound. Integration, fresh replay and review are separate.
