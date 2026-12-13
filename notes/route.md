# Finite choices at a silent source

13 December 2026 · [Issue 60](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/60) · codex/TLCA-14-route · base 6d133a94d9a4721f7c758c65a7a7dbe3c28396ea

## Plan

The first game of [issue 58](contact.md) lets replay intercept a redirect even when it has already seen a different source reply. It also leaves the alignment functions unspecified outside their finite domain. Compute the slot map by position instead. Require that all source replies agree with the response. For a plain copy require that both ends also agree on the kind of reply, including the key in a token. On an intercept the destination can display anything.

Prove these changes leave the existence of a strategy intact by strengthening the forward proof. The backward proof needs no new assumption. Then prove response uniqueness for an observed source and classify the other case by at most one listed key or plain copying. Try incompatible posts and an empty redirect domain. The observer fixes the vector of new names. This does not by itself furnish a deterministic allocator, prove a bound on the duration or remove routing decisions.

## Outcome

[Step.unique, dispatched and forward](../formal/FrontierResearch/ContactChoice.lean) prove uniqueness for the fixed job or challenge and supplied new names. All slot maps are now computed. On a replay at an idle source, [routed and tickets](../formal/FrontierResearch/ContactChoice.lean) identify the only remaining choice. It is either an ordinary copy of the visible signal or one of the names already listed on the replay. The theorem requires an actual challenge. With both ends silent no challenge exists. The choice determines the entire successor including the address map, even on an inconsistent board.

Rebuilt [the equivalences](../formal/FrontierResearch/ContactExact.lean) and [the controls](../formal/FrontierResearch/ContactChecks.lean) against the restricted operations. The order of jobs and actions belongs to the scheduler. In Wins the name lists belong to the opponent up to the finite exclusion in New. May permits arbitrary lists of the prescribed size. Equivalence does not assert that every choice of old, reused names works.

## Opposite continuations

A destination displays token 1. The source is silent, and key 0 points back to that destination. Both a plain copy and an interception are legal. A zero probe on 0 at the silent end rules out interception. A zero probe on 1 there rules out copying. [The checked pair](../formal/FrontierResearch/ContactFork.lean) uses just the untyped rules. The bad token and its probe survive every further contact. The example concerns arbitrary boards, with no assertion that this precise board is reachable from the empty initial state. It rules out either constant policy for arbitrary boards. Both tests differ in one probe.
