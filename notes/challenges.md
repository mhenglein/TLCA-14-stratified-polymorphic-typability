# Let the opponent schedule the interaction

13 December 2026. Codex TLCA-14-batches, [issue 48](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/48), A008. Base 679843bdf6f28973be4bd0018affd76cb3ace42d. Exploratory proof outline.

## Claim to test

Replace existential scheduling by a game with a finite deadline. At every board an observer may examine any input, return or hidden body, or demand the check of any private key probe. Every inspection must terminate and no probe may expose its key too late. The observer can choose either of two moves.

- Exhibit any two different replies on one channel, specifying which reply must remain.
- Select any replay with a post at either end.

When there is a challenge, the player must take one of the local responses from [the forced machine](forced.md) to that specific challenge. Impossible collisions lose. Every response costs one round. A quiet board ends the play. Neither a rearrangement of the board nor an arbitrary address identification counts as a response. No fairness assumption. The player must win within one common finite number of rounds against all choices by the observer.

## Proof route

Soundness follows by induction on the deadline. At a genuine conflict take the promised reply and invert it. If there is no possible conflict take silence at all unused channels simultaneously and reconstruct values by terminating inspection. In the other direction the cost of the current valuation bounds all plays of a suitable strategy. Show a strict decrease for each possible challenge, including the two orientations of comparisons and active replays at their destination only. Test whether a key guessed for private copying can be fixed instead, using permutation invariance of a fresh key. Reject a claim about arbitrary losing plays. Distinguish the initial decisions to share from these later interactions. No changes to the accepted TLCA rule.
