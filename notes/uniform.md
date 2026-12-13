# Every independent choice in a self-call

13 December 2026 · [Issue 37](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/37) · Codex TLCA-14-uniform · base 2fd36e671380caeb10b20a0ac1105d4a08ced0ec

## Proposed test

The [mixed example](mixed.md) defeats separate whole-receiver tests but succeeds in exposing a bad application by mixing the two inputs. Does testing every mixed application fix that gap for D? Consider Tₘ(D,I,Vₘ) from [the exchange law](exchange.md), with Vₘ = λy.Pₘ, ignoring y. Here I is the identity and Pₘ returns the first of m inputs. The two uses by D can pick independently from I and Vₘ. All four applications should work at zero. Try to prove a threshold of m+1 nonetheless.

## Route

1. At n ≤ m exchange the passive and active arguments while retaining exactly the type at the entry to D. Contract both active calls, with the same number of prunings on the two sides. This gives a type shared by I and Vₘ at which self-application has to work.
2. In a normalized derivation, follow the extreme left path through arrows and quantifiers. If the two terms have a common arrow type ending there at a free atom, I carries it to the extreme left of the result. Vₘ forces it deep into that result. Show that no leading quantifier can change the length of the left path at order n.
3. Applying a variable to itself would have to change this length. Use the high-order independence theorem for the other direction. Test m = 1, where four choices reduce easily and the order-one problem already occurs, and m = 2. Check that the two choices at each site have independent, ordinary derivations at order zero.

## Result

The proposed test fails. Even allowing all four independent choices in the final self-application misses an arbitrarily large cost. This concerns the two slots of that one application. It does not assert that all possible tests with arbitrary additional operations fail.

### An exact rule for the number of inputs

For [Tₘ(H,U,V)](exchange.md), fix n ≥ 2. Call the following proof condition joint. In one context H has type A → B, and U and V both have type A. The three terms may be open and may share free variables. This condition mentions types and serves only as an intermediate lemma.

- If m ≥ n, [membership implies the joint condition](../formal/FrontierResearch/Joint.lean#L60). Normalize, so the parameter x of the projection redex has the same type as the projection. The first domain is locked. Use the passive argument proof to replace V by U at the active site without changing any other result type. Keep the original proof of that active use as well. Take the type A used at the actual application of H. Substitute Pₘ in both proofs and contract the projection calls. Normalize the proof of H and both argument proofs together whenever a beta step needs pruning. Each pruning changes A identically on all three judgments. The two projected values are U and V. Remove the unused fresh slot by moving free variables to universal leaves. We have one common input and receiver.
- Conversely, from a common A give Pₘ first input A, followed by m−1 ignored arguments and return A. Give f the universal leaf. This works for every m ≥ 1 using only order-two openings for the ignored inputs. See [Joint.build](../formal/FrontierResearch/Joint.lean).

Thus at fixed n, if the test passes at **any one** arity m ≥ n it passes at **all positive** arities. This [untyped consequence](../formal/FrontierResearch/Joint.lean#L112) is an equivalence. Below n the exact criterion remains the independent tests U and H V.

### Why identity and a constant cannot share

Write ℓ(A) for the number of arrows on the path down first domains, skipping all quantifiers. Assume n ≤ m and use normalized proofs for I and Vₘ at a common type A. We show that no opening of its leading quantifiers can change ℓ.

First suppose a free atom a is the final leaf on that path. Then it occurs below more than m−1 arrows in A. At an arrow X → Y, the identity proves y : Y from y : X. The leaf a of X is still the leftmost leaf of Y. Generalization cannot bind an atom of X, and opening cannot replace a free atom. The constant proves Pₘ : Y. The projection return lemma therefore places a below at least m arrows in Y, because it occurs in the first domain. At a leading quantifier reopen the constant proof with the very atom used to generalize the identity proof. Raw generalization permits vacuous and over-level binders. Normalization has removed them, keeping only legal openings. The path skips quantifiers even inside domains. Its final atom is free, so no binder on the way shadows it. Induct on that proof. The [formal bound](../formal/FrontierResearch/Uniform.lean#L98) is m < level in A.

To open a leading binder of A, look at the identity proof immediately before its last generalization. Reopen the constant proof with the same atom. It cannot be the leftmost leaf by the bound just proved, since its generalization is live at n ≤ m. Hence no replacement at that binder can change ℓ. After a legal opening both terms retain the same type, so the argument [iterates](../formal/FrontierResearch/Uniform.lean#L142).

A proof of D at input A gives x x with x : A. The function use has type B → C obtained just by openings, so ℓ(A) = ℓ(B)+1. The argument use has type B. Its openings cannot shorten a left path and generalization preserves its length. Hence ℓ(B) ≥ ℓ(A), a contradiction. This is [incompatible](../formal/FrontierResearch/Uniform.lean#L162).

### Controls and limits

[D I](../formal/FrontierResearch/Joint.lean#L144) and [D Vₘ](../formal/FrontierResearch/Joint.lean#L122) both need exactly two. At each of the [four applications](../formal/FrontierResearch/Joint.lean#L128) choose any available argument type at zero. I returns that value and Vₘ ignores it. Thus no application requires polymorphic specialization. The [whole program](../formal/FrontierResearch/Joint.lean#L155) requires m+1, using independence above m for the upper bound. If n = 0, lift to n = 1 before the contradiction. The first thresholds are two at m = 1 and three at m = 2. For every n ≥ 2 choose m = n.

This refutes the proposed test of four applications. The remaining task is to express the obligation to make a single uniform choice before duplication in a general untyped dynamics. The joint condition itself does not meet that requirement.
