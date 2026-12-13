# The head of an arbitrary second entry

13 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/124) · Codex TLCA-14-heads · base 00c14b4e328914a2f25596a33c5e7850f2f5e0ae

## Route before implementation

For a self-call sharing I and λy.λz₁…zₚ.y M₁ … M_q, show p = q for every order. The Mᵢ can be arbitrary. Open both reduced typings under the generalized variables at the same fresh names. If the first domain of I ends internally, its length cannot grow at any use and the self-call fails. Otherwise its free terminal name persists through using the variable in I and through every application and abstraction in the second term. Count the change in the two result lengths. The difference is p − q, which must be zero.

Now fix n = 2. By the arity bound, no lambda can follow the initial one. A closed normal body under one binder must be that variable with zero or more arguments. Prove this by decomposing the left application spine. The first result then forces zero arguments. Give the converse by the explicit typing of D I. Transfer to the selector program with k ≥ 1 trailing copies of I via the joint lemma. Check the k = 0 boundary and that order three admits a non-identity constant.

This would leave arbitrary pairs and higher orders open. It would not justify replacing an arbitrary term by its normal form.

## Result

[HeadBalance.atTwo](../formal/FrontierResearch/HeadBalance.lean) proves both directions for every closed normal second entry and at least one trailing argument. The exclusive answer is I. The length argument `balance` works at any order for calls returning the first binder. It restricts the number of arguments only. It gives no converse for arbitrary argument lists.

Even for arbitrary initial terms, if the receiver reduces to D, the first entry to I and the second to a closed normal form, acceptance at order two forces that form to be I. The proof `reduct` preserves the common input across all three reductions. This implication cannot simply be reversed. Erasing a failing argument can give I.

`controls` checks I, D, a constant returning I and one expansion. The constant fails at two when k = 1 and passes when k = 0 or the order rises to three.
