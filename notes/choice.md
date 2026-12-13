# Can actual calls drive all copying?

13 December 2026 · [Issue 55](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/55) · [base](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/5d110b586cc7beefa2b9efd10da80e9e23a14402) · A008

## Attempt

Remove the choice to publish or request. First try to group calls only when ordinary evaluation actually exposes two uses of the same closure. Then try every independent mixed choice after a copy. Require a proof valid in open contexts and reversible on arbitrary terms.

## Outcome

An independent reader tested these proposals against two earlier obstructions. No new completeness argument resulted.

1. Any account invariant under the observations in [C018](../research/claims/C018.md) fails. Its two guarded terms at m = n are closed and agree under every such contextual test. The first projection needs n+1, the last needs two. Their distinguishing binding link is erased before ordinary interaction can expose it. Testing isolated subterms can distinguish it. The theorem does not exclude a machine that examines all dormant links.
2. Testing just the four mixed applications in [C019](../research/claims/C019.md) plus the two individual duplications fails for the same choice m = n. The mixed applications work at zero and each duplication at two. The shared term requires n+1. A common obligation must survive duplication.

The exact [game](../research/claims/C022.md) sees dormant links and preserves a common redirect. Its private actions retain decisions about the use of universal quantifiers. Merely searching all these choices, even deterministically, does not answer the objection. The next attack must test uniform sharing across latent links using a separate operation on terms. No impossibility claim for that stronger test follows.
