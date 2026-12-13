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

## From quiet channels to arbitrary interruptions

[The rules](../formal/FrontierResearch/ContactGame.lean) separate the opponent's challenge from the local reply. A transmission fires only on a posted source. A replay may be triggered from either side. A collision keeps one actual call as a witness and removes the other. The only place that may guess a redirect is replay, on a name in its given finite list. Every visible descent must terminate and a probe can fail at any intermediate position. A deadline bounds further contacts for every schedule and all sufficiently fresh name vectors.

[Answer.back](../formal/FrontierResearch/ContactBack.lean) reconstructs every allowed step, even with no trim or level hypothesis on a recovered type. [Runs.sound](../formal/FrontierResearch/ContactSound.lean) reads a finished board and works backwards through any schedule. A dormant input gets the same wildcard as a visible star. This works for arbitrary boards when n is positive. The converse will require stronger invariants on which boards we start from. The two program implications and the extent of any surviving guesses still need checking.

## Uniform bound between program steps

[deadline](../formal/FrontierResearch/ContactComplete.lean) proves the converse for boards with a proper valuation satisfying the [strong invariant](../formal/FrontierResearch/ContactStrong.lean). A contact chooses the left or right action according to the reply it actually sees. When replay runs backwards the only ambiguity is whether a private name supplied the observed traffic or the visible reply was copied. A wildcard can absorb a transmission, but never a probe at an exposed token.

The trial factor twelve above would not cover four replays at full price. In the checked argument a leaf costs one, private keys cost nothing, and a call has weight 24 times the sum of its two children. A posted call costs its weight. A transfer or replay costs four times the sum at its ends, halved for a replay with no redirects. A meeting removes one call and pays at most sixteen times its child sum. Propagation can afford both new calls plus replays to their children. An interception replaces a nonempty replay with an empty one and saves at least the source cost. This one sum pays for transmissions too. No bound on the unknown valuation follows.

[Meet](../formal/FrontierResearch/ContactMeet.lean), [send](../formal/FrontierResearch/ContactSend.lean) and [replay](../formal/FrontierResearch/ContactReplay.lean) passed the targeted Lean build. Next test whether the same invariant survives arbitrary interruptions during program execution and whether the final outcome is independent of the scheduler.

## One successful trace suffices against every scheduler

[ContactProgram](../formal/FrontierResearch/ContactProgram.lean) gives two observations of the very same instructions. In May any two name lists of the right size are allowed at program entry. Even previously used names are allowed. In Wins every sufficiently fresh list has to work. The scheduler can select any closure and interrupt it at each step for any active communication. Replays alone can choose a redirect for observed traffic. No job selects a publication, request, instantiation, length or invisible reply. The two kinds of ordinary application are disjoint on syntax.

[ContactTrace](../formal/FrontierResearch/ContactTrace.lean) reconstructs a typing from one finite run with just a terminal safety check. [ContactLaunch](../formal/FrontierResearch/ContactLaunch.lean) starts a job with its receiver fixed in advance. [ContactExact](../formal/FrontierResearch/ContactExact.lean) checks transport of all waiting closures across every response and proves May iff Wins iff typability for every positive n, with no closure condition on the term. Lean 4.33.1 built the targeted module. Independent assessment of the operational interpretation and release verification remain separate.

## Tests

[ContactChecks](../formal/FrontierResearch/ContactChecks.lean) builds with the two-way proof. At order two a replay of 0 to 1 cannot reach into a call that binds 0. A call copied with free 0 redirected to 1 cannot bind that 1 on delivery. Each rejection has a passing control differing by one key. Two tests of the machine alone reject a return to the same address and a visible token beyond budget. The program-level controls for the ordinary redex, projections, the four mixed inputs, unexecuted links and an erased loop explicitly use earlier typing results. These controls do not constitute independent searches or direct runs.
