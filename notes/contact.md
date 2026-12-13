# One response per observed call

13 December 2026 · [Issue 58](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/58) · Codex TLCA-14-contact · base 46ccb5bedc8f45d198dc075b31044f504677c48e

## Route before implementation

Test the last version in [the interface notes](fixed.md). A transmission uses its reserved receiver keys and responds only to a source post. Sharing involves one table of redirects for both children. Implement one simultaneous replay in place of a sequence when images contain no source keys. The board is untyped. The proof must not assume unseen slots are live. All schedules and inspections include dormant subterms.

Simplify collisions by sending both calls to one new set of private names and comparing both inputs and both returns there. A fresh choice means all sufficiently new lists of B distinct natural numbers. Test all such choices. The program never chooses how many keys to allocate. Unused positions just carry no traffic. Every other address connection must be a consequence of traffic.

For soundness read a successful terminal board using a star for idle ports. Invert fresh calls by proving the renamed reading, even at an untrimmed endpoint. For necessity given trimmed derivations keep one presentation of a call at every observed port. For a fresh list K expose the top binders using the names of K in order. The old links must still work when passing another call through that presentation. Prove simultaneous replacement for the shared input and return. For termination make the weight at a call twelve times the sum of the weights at its two children. A collision pays for four replays. Give transmissions a separate decreasing count because they may expose large new calls. A term step reduces the pending syntax size and may add transmissions.

Explicit rejection tests include the erased loop, conflicting keys, the two directions of capture, a call returning to itself, D Pₙ and the joint case C019. Success on D I must allow both branches to hit the same redirect. A formal equivalence alone will not decide if the new operations meet the user's standard. Require adversarial assessment of the surviving choices.

## Fixed-vector proof checks

[reservation](../formal/FrontierResearch/ContactReserve.lean) supplies both freshness hypotheses from a single bound. This answers the reader who asked how to protect the captured context. The forward dispatch lemma alone only assumes freshness for its result. Apply it at a name list above the maximum bound for the context and the result together.

[shared and sharedBack](../formal/FrontierResearch/ContactReserve.lean) prove agreement of both children under a single table of redirects. [simultaneous](../formal/FrontierResearch/ContactNames.lean) uses the fact that none of those redirects contains a name in the domain. [packNames and align](../formal/FrontierResearch/ContactNames.lean) justify renaming an exposed call to a fresh vector and reading it back. The reconstruction does not require all slots to be used. [passUnder](../formal/FrontierResearch/ContactNames.lean) moves a substitution under a distinct list of private names protected from all the redirects. Build and declaration checks passed on Lean 4.33.1. These are local results pending an actual contact game.
