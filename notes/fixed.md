# Fixed interfaces for calls

13 December 2026 · Codex TLCA-14-fixed · [Issue 56](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/56) · base 5d110b586cc7beefa2b9efd10da80e9e23a14402

## Question

Can we remove both optional private actions in the game for every order n ≥ 2? The aim is a game whose program steps are deterministic for a given scheduled job. Only actual observations on the board should demand a reply. The main counterexamples to weaker proposals remain the hidden use in C018 and the four mixed choices in C019.

## First obstruction

Putting B = 2^(n−1) leading binders, padding by vacuity, on every subtree does not commute with substitution. If the leaf a has its own vacuous prefix, inserting a polymorphic argument below that prefix gives two prefixes. An actual address serving a parameter must be able to take on the whole reply at that position, including its private channels. Test the identity at its own polymorphic type. Blind padding distinguishes what the call itself cannot see.

## Plan

1. Every sending job should be able to open a service all the way to an ordinary call or leaf, even if some of its response is passed through unchanged. For the latter, open remaining parameters with fresh atoms and immediately reabstract, lifting the operation through any final closings. Prove the exact bound, including the exceptional identity-on-types binder. An initial derivation fixes an arbitrary result, so establish both directions with fixed environments and endpoints.
2. Attach B private inputs to each call, leaving an unused slot invisible. Use a separate case for a free token and one for unconstrained service. Copy through further calls with a uniform redirect for each requested input. Test all nesting depths and keep the keys fresh for the entire captured environment. In particular explain how a silent payload can later be forced to be a call without committing its response in advance.
3. Check that every move of the new game responds to an actual communication. No advance choice of how many inputs to publish or request and no presumed classification of an unused port. If fixed arity is just a deterministic way to search the earlier game, reject the claim of a new operational characterization.

## Full exposure

[fullBlock](../formal/FrontierResearch/FixedPrefix.lean#L85) gives the first step. The hypothesis is a reduced derivation in a trimmed locally closed context. Its ordinary syntax rule produces A and its final result is T. Keep both endpoints. Perform exactly as many openings as A has leading binders, arrive at a type with no leading binder, then perform exactly as many closings as T has leading binders. Both counts are at most B. These are statements about typing, not yet a new game.

Start with the old intermediate value U. Open each of its leading binders with a fresh atom absent from the context and current body. Closing again in reverse order recovers U. Insert these two chains into the old proof. The new midpoint is a leaf or arrow. Compress the longer opening chain by folding all later replacements after an identity-on-types binder into its only opening. The result uses at most the prefix length of A. One opening reduces prefix length by at most one, so reaching the midpoint actually takes exactly this length. The count for closing is immediate by addition. Conversely [fullBlockBack](../formal/FrontierResearch/FixedPrefix.lean) recovers the original judgment from these chains. No global type approximation or search argument is involved.

Checked with `lake build FrontierResearch.FixedPrefix` in formal on 4.33.1 and read back both statements and axiom sets. The intermediate proof uses [closeAfterOpen](../formal/FrontierResearch/BatchValue.lean#L75), which is a type identity independent of the earlier game rules.
