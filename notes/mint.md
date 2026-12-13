# Allocating names from the board

13 December 2026 · [Issue 61](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/61) · codex/TLCA-14-mint · base 5441a555641600a53bb9f8e88b84f3c8f6e05a81

## Route

Compute the next block above the keys actually on the board. Reserve two consecutive blocks when a closure is selected. A collision, replay or transmission uses just the first block. Test the stronger adversarial game against the permissive one-run test in #58. In the existence proof a lift of all free atoms at or above the first new index should clear that block without affecting old traffic. This includes waiting jobs. At ordinary application clear the second block only after decomposing the function and setting up the transmission. This avoids an assumption about invisible names in an intermediate value. Check whether the lift preserves the deadline.

The original #59 reviewer questioned the unrestricted functions on replay, old name reuse and whether a temporary unsafe board can reach silence. The function r on a copying rule is part of the challenged message. The rule has no choice of r. #60 makes all initial maps computable, proves answer uniqueness at fixed tickets and removes even off-domain choices. The new target is that a single trace, checked only at the end with arbitrary name reuse, still gives bounded play with the computed allocations. Seek a positional policy stated entirely with machine predicates.

## Computed allocation passes

[base and lot](../formal/FrontierResearch/ContactGame.lean) compute a block from the names on the current board. [ContactLift](../formal/FrontierResearch/ContactLift.lean) shifts every hidden atom above that base by one block. It fixes all labels already present and preserves depth, opening, simultaneous replacement and cost. The [launch proof](../formal/FrontierResearch/ContactLaunch.lean) repeats the lift only after the old result has been sent. It protects the first allocation while making room for the silent call site. The older [reservation lemma](../formal/FrontierResearch/ContactReserve.lean) gave only a cofinite allocation. It is no longer needed to launch a job.

[Wins](../formal/FrontierResearch/ContactProgram.lean) now always uses these computed lists. [May](../formal/FrontierResearch/ContactProgram.lean) deliberately keeps the more permissive rules. [schedule](../formal/FrontierResearch/ContactExact.lean) still proves their equivalence on programs. Build and regression tests passed on Lean 4.33.1. No specific loose trace has to be convertible step for step to a winning run.
