# One deadline and one routing policy

13 December 2026 · [Issue 62](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/62) · codex/TLCA-14-policy · base f4281a6089890b853384feb001768c2e6b5c2f82

## Plan

Take the machine with computed allocations. Bound together all choices of closure and active contact including permutations of the remaining finite list. Turn any winning nested budget into a single finite bound using this finite cover of the immediate challenges. Always play at the minimum remaining bound and take the first available route on the finite list that attains a smaller bound. Check that the policy is unique, has no derivation or valuation argument, needs no history and is used for every program of the same order. Try the zero-time and no-enabled cases first. Preserve a distinction between a mathematical policy and executable code.

## Outcome

[oneClock](../formal/FrontierResearch/ContactClock.lean) proves that one bound suffices by enclosing the opponent's next demands in a finite list. The list uses words of bounded length to cover even permutations of the remainder. One takes a maximum of the finitely many successful continuation times. This does not require a global bound on reachable board sizes.

[Policy](../formal/FrontierResearch/ContactPolicy.lean) takes the least attainable remaining time. On an enabled demand choose the first ticket whose successor can meet the shorter deadline, trying an ordinary copy before the listed keys. A demand fixes which reply survives a clash. [positional](../formal/FrontierResearch/ContactPolicy.lean) proves that following the same policy on every turn costs no extra time, for arbitrary positions and finite deadlines. Like a shortest-path policy it is a mathematical relation. It can entail lookahead. It has no claim to be a total search algorithm.

[policyExact and robust](../formal/FrontierResearch/ContactDecision.lean) apply to every positive n and every finite term. One loose success implies bounded play by this fixed policy under every schedule with machine-chosen names. The reverse direction uses a single such play. This removes the suggestion that a winning policy must inspect a derivation or hypothetical type assignment. Reduced typings still prove the converse implication. This says nothing about a test using ordinary beta traces alone. The new rules still operate on calls with private keys.

Targeted build of ContactDecision passed on Lean 4.33.1. The independent issues, registry and aggregate checks will track the integrated snapshot.
