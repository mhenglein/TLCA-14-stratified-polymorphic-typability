# Readback of the exchange law

13 December 2026 · [Issue 33](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/33). Independent internal Codex readings, summarized by the integrator.

## Which exchanges are justified?

The first reader checked the argument and [b867ddb](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/b867ddb4171237c648256dc5ba1ea1c8ce3805a6). A locked first domain is unchanged as a whole type, including nested quantifiers. The two routes must be disjoint and descend through applications only. In contrast, the surrounding context can have any depth and any pending argument list. The reader found no gap for any natural n in SwapStep.iff. The corollaries for Tₘ carry stronger lower bounds on n, and the arbitrary input terms in independent really may be open and share free variables.

The case n > m uses a receiver D with Pₙ₊₁ and I. It witnesses failure of universal validity even in one specific pattern of calls. This does not classify arbitrary permutations.

## Failure of a proposed sufficiency test

The reader pointed out that reaching a typable normal form by reductions and permitted exchanges cannot suffice. For n ≥ 2 the term D Pₙ is excluded at n and already has a path to a term typable at zero. No exchange is needed. The impossibility follows from [the two-step example](../formal/FrontierResearch/Traces.lean) and [projection order](../formal/FrontierResearch/Trees.lean#L142).

## Testing the two inputs independently

The same reader checked [495929c](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/495929cffc00dac604736864a91a6de6ff26c7bf). They reconstructed Hₘ K and Hₘ L at two using S = ∀a.(a → a), X = ∀a.(a → S), K of type S → X and L of type X. The first active step in the erased argument is at function, body, argument. It leaves the passive use untouched. The exchange then crosses only applications and produces (L I Fₘ) (K I L) after supplying the projections. This reaches Fₘ I and then D Pₘ, with no appeal to reversing beta.

The reader confirmed the upper bound by independence above m, including m = 1. This disproves sufficiency of the two independent tests for n ≤ m. They found no argument for completeness of a stronger dynamics. See the [mixed proof](../notes/mixed.md). Neither internal reading is an external endorsement.
