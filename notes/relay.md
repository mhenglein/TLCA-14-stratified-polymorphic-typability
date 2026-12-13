# Sharing through one projection

13 December 2026 · [Issue 40](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/40) · Codex TLCA-14-relay · proof base d698eaa6ced9fa1429285f28a6e112869558df82

## Operational proposal

Take any occurrence of (λx.M) A. Choose m ≥ n ≥ 2, Pₘ the first projection of arity m and p,w fresh. Replace the redex by

    (λp.(λw.M[x := p A I … I]) (p A)) Pₘ

with m−1 trailing identities at each substituted occurrence. The additional call p A stays outside the scope of w. It preserves the obligation to check A even in an erasing redex. Substitution is simultaneous and avoids capture. The application may have an arbitrary list of pending arguments and may be inside any term.

## Plan before implementation

Prove that this replacement preserves and reflects membership. Supply a fixed domain and instantiate the ignored inputs independently in the forward direction. In the reverse direction normalize, read the domain from the extra call, and replace every other p A by Pₘ x at that same domain. The new x assumption cannot block a generalization because every free atom in its type already occurs in the type of p. Show exactly how this replacement travels under binders. Now beta reduction under the lambda for x should recover the original term. Verify a route from the transformed term to the ordinary contractum as well. Test a smaller m by D Pₙ. A successful result still needs an independent criterion for evaluating the remaining projection calls.

## Result

The proposed equivalence holds. At smaller arities there is a second exact equivalence. With w fresh let

    R     = (λx.M) A
    S     = M[x := A]
    E     = (λw.S) A
    Bₘ    = (λp.(λw.M[x := p A I … I]) (p A)) Pₘ

The identities occur exactly m−1 times per copy. For every n ≥ 2, m ≥ 1 and any one-hole context C including pending arguments and binders, [the theorem](../formal/FrontierResearch/RelayProof.lean#L188) says

- if m ≥ n, C[Bₘ] belongs iff C[R] belongs,
- if m < n, C[Bₘ] belongs iff C[E] belongs.

The same constructed term Bₘ has both properties at different orders. [Execution](../formal/FrontierResearch/RelayRun.lean#L130) always has a path Bₘ →* S, by dropping the extra input and supplying Pₘ. This is a finite path, with no assumption on normalization of M or A. The input may be open. Variables free at the selected redex can be bound in C. No independence of the context and the input is assumed. The slot number in the formalization counts from zero and k = m−1.

### Large arities

Start with a normalized proof of C[R]. The function at the chosen application has arrow type X → Y, with the lambda rule giving it directly. Supply Pₘ at the type that takes X, ignores the next m−1 inputs and returns X. Each ignored domain is generalized at its own arrow, so opening costs two. This gives p A I … I the type X. Substitute it for x in the body proof. The extra call p A also has a type. Reconstruct the outer context unchanged. See [encode](../formal/FrontierResearch/RelayProof.lean#L16).

In the reverse direction suppose the projection is supplied at type Q. By the [projection lemma](../formal/FrontierResearch/Return.lean#L126) the first domain X is locked. Every occurrence of p as a function takes exactly X. The extra p A ensures a proof of A at X in the original context, by substituting the actual projection for p. This also establishes that X is locally closed.

In the body, change the assumption p:Q to x:X. At each p A the function can now be Pₘ at the very type previously obtained for p. Give x the required X. The replacement is valid under inner binders by weakening the closed projection. Generalizations remain legal because X has no free atom absent from Q. Other variable lookups stay the same. The [replacement proof](../formal/FrontierResearch/Relay.lean#L94) follows all intervening rules. This is one coordinated change, including occurrences under different binders.

Now rebuild the original redex with Pₘ x I … I in place of x. Keep any rules above the chosen occurrence. Under the lambda for x reduce each such call back to x. [Strong subject reduction](../formal/FrontierResearch/Contract.lean#L69) gives C[R]. See [decode](../formal/FrontierResearch/RelayProof.lean#L40) and [backward](../formal/FrontierResearch/RelayProof.lean#L127).

### Small arities

Start with C[E]. Contract its erasing redex in the normalized derivation to obtain S at the required output type. Also keep the proof of A used as the ignored argument. Give Pₘ the scheme quantifying its first domain and the returned copy together. Opening that binder costs m+1 ≤ n. Independently at each actual inserted copy of A use the type that copy had in the proof of S. The [insertion lemma](../formal/FrontierResearch/Relay.lean#L178) works under binders, where the proof can use local assumptions. The extra p A uses the saved input proof. See [release](../formal/FrontierResearch/RelayProof.lean#L66).

Conversely recover the ignored argument from p A by substituting Pₘ. Remove the guard, substitute Pₘ in the body and rebuild the ignored argument outside the new result before returning to the surrounding context. The remaining calls reduce back to A. This gives C[E] even without the arity hypothesis. See [retainInput](../formal/FrontierResearch/RelayProof.lean#L85). Retaining A matters in an arbitrary surrounding context. One cannot discharge it by testing A separately with unrelated assumptions.

### Controls and scope

At any n > m the [sharpness witness](../formal/FrontierResearch/RelayProof.lean#L199) uses D Pₙ₊₁. Its ordinary contractum Pₙ₊₁ Pₙ₊₁ accepts the supplied value by fixing that first domain. The original redex needs n+2, so reflection to the original fails. At every n ≥ 2, even m = 1, omitting the [extra input](../formal/FrontierResearch/RelayProof.lean#L213) would lose D Pₙ₊₁ in a constant body returning I. Both witnesses are closed.

The law gives a uniform way of carrying an arbitrary sharing requirement through substitution. It does not decide the terms that still contain this projection. A rule that simply reintroduces the original redex there can loop. The outstanding problem is to test these calls operationally without using typing or the structural colouring criterion.
