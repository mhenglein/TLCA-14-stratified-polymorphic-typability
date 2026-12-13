# Switching inputs between two calls

13 December 2026 · [issue 31](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/31) · Codex TLCA-14-exchange · base 412988f545bdecbb88ed9699b968a7938da5fb18

## Plan

Consider (λx.f (x U) (D (x V I … I))) Pₘ, with m−1 final identities. U and V are closed first or last projections of arity m. When n ≤ m, the first domain of the type assigned to x is locked. Prove that two calls must accept exactly the same domain. Change V to U in the second call, with no new choice or typing labels in the operation. Follow the switched term by ordinary steps exposing D U. Try the construction when both are the last projection, and test whether it can still work after setting just the unobserved U to the first projection. Erase the entire expression and close f. A separate proof will compare strong computations including all addresses and copy sites.

First check direct calls in the same context with arbitrary further arguments and intervening type rules. Avoid assuming agreement between unrelated contexts. Test n = 2, m = 1 and m = 2, n = m and n > m, shadowing, and passive closed inputs. Record whether this is only a necessary operation or gives a two-way law. The universal operational question remains distinct.

## The untyped operation

In (λx.M) Pₘ choose two disjoint calls x U and x V reachable from M by descending through applications only. Exchange their first arguments. More arguments may follow either call. The redex as a whole can sit in any surrounding term context. Above the two calls, no lambda intervenes before their binder. The arguments themselves are arbitrary open terms.

[SwapStep.iff](../formal/FrontierResearch/Exchange.lean#L159) proves that this step preserves and reflects membership at every n ≤ m, including zero. [exactSwap](../formal/FrontierResearch/Switch.lean) shows that for each n > m even a fixed pattern of calls can fail. The step is an additional operation on untyped terms. It is not beta reduction.

## Proof

Normalize the typing of the projection redex. The common assumption X is a type of Pₘ, so its first domain is locked for n ≤ m by [firstLocked](../formal/FrontierResearch/Return.lean#L126). When using x, no generalization can touch its first domain. No legal leading opening can hit that domain either. Stripping just the leading quantifiers of X and taking the first input therefore gives the same type at both calls, including any quantifiers in that input itself. [sameInput](../formal/FrontierResearch/Exchange.lean#L34) proves equality, which is stronger than equal arrow counts.

Both calls are in the same term context. Swap their input proofs. Each application still has the original output, so all type rules on the paths back can be replayed. Restore the surrounding proof, including any lambdas and type rules outside the redex. The operation is its own inverse.

## What becomes visible

Write I = λz.z. Take fresh f, x, w and arbitrary terms H, U, V. Let

    Bₘ(H,U,V) = (λx.f (x U) (H (x V I … I))) Pₘ
    Tₘ(H,U,V) = λf.(λw.I) Bₘ(H,U,V)

There are exactly m−1 copies of I after V. In Lean k = m−1. All three supplied terms are shifted across the new binders. For n ≥ 2 the wrapper preserves membership by abstraction and erasure.

1. Membership of Tₘ(H,U,V) implies membership of H V. Contract the projection redex in Bₘ. Take the second argument of f and contract the m applications of Pₘ on the right. Remove the unused fresh slot. For n ≤ m, exchanging first also gives H U. This is [bothUses](../formal/FrontierResearch/Switch.lean#L80).
2. Tₘ(H,V,V) belongs exactly when H V belongs. For the reverse, take a proof of H V with V at B. The projection can take B and, after m−1 ignored inputs, return B. Use this same domain for each occurrence of x. Each ignored input gets a separate universal binder, opened at cost two. Give f the universal leaf so it can accept both results. See [twin](../formal/FrontierResearch/Switch.lean#L131).
3. For n ≥ m+1 the exact test is membership of U and H V separately. Use the projection scheme in [Trees](../formal/FrontierResearch/Trees.lean#L62). In a common context specialize the two first inputs independently to their required types. Conversely take the subterm U and use step 1. See [independent](../formal/FrontierResearch/Switch.lean#L143). With H = D, U = Pₙ₊₁ and V = I, the test passes, but the exchanged one forces D Pₙ₊₁, excluded by the projection bound. Thus universal validity of the exchange is equivalent to n ≤ m.
4. For H = D and U = Pₘ the exact test is n ≥ m+1 and membership of D V. Indeed below the threshold exchange would expose D Pₘ. Above it use step 3. See [threshold](../formal/FrontierResearch/Switch.lean#L165).

With V the last projection on m ≥ 2 arguments, Tₘ(D,V,V) has order two and Tₘ(D,Pₘ,V) has order m+1. For m = 1 the two projections coincide. [Issue 32](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/32) studies whether ordinary computation can see this change. No completeness result for a general combination of exchanges and reductions follows from the proof.
