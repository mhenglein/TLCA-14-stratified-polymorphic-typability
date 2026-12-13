# Fixed interfaces for calls

13 December 2026 · Codex TLCA-14-fixed · [Issue 56](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/56) · base 5d110b586cc7beefa2b9efd10da80e9e23a14402

## Question

Can we remove both optional private actions in the game for every order n ≥ 2? The aim is a game whose program steps are deterministic for a given scheduled job. Only actual observations on the board should demand a reply. The main counterexamples to weaker proposals remain the hidden use in C018 and the four mixed choices in C019.

## First obstruction

Putting B = 2^(n−1) leading binders, padding by vacuity, on every subtree does not commute with substitution. If the leaf a has its own vacuous prefix, inserting a polymorphic argument below that prefix gives two prefixes. An actual address serving a parameter must be able to take on the whole reply at that position, including its private channels. Test the identity at its own polymorphic type. Blind padding distinguishes what the call itself cannot see.

## Plan

1. Every sending job should be able to open a service all the way to an ordinary call or leaf, even if some of its response is passed through unchanged. For the latter, open remaining parameters with fresh atoms and immediately reabstract, lifting the operation through any final closings. Prove the exact bound, including the exceptional identity-on-types binder. An initial derivation fixes an arbitrary result, so establish both directions with fixed environments and endpoints.
2. Attach B private inputs to each call, leaving an unused slot invisible. Use a separate case for a free token and one for unconstrained service. Copy through further calls with a uniform redirect for each requested input. Test all nesting depths and keep the keys fresh for the entire captured environment. In particular explain how a silent payload can later be forced to be a call without committing its response in advance.
3. Check that every move of the new game responds to an actual communication. No advance choice of how many inputs to publish or request and no presumed classification of an unused port. If fixed arity is just a deterministic way to search the earlier game, reject the claim of a new operational characterization.

## Full exposure

[fullBlock](../formal/FrontierResearch/FixedPrefix.lean#L85) gives the first step. The hypothesis is a reduced derivation in a trimmed locally closed context. Its ordinary syntax rule produces A and its final result is T. Keep both endpoints. Perform exactly as many openings as A has leading binders, arrive at a type with no leading binder, then perform exactly as many closings as T has leading binders. Both counts are at most B. These are statements about typing, not yet a new game.

Start with the old intermediate value U. Open each of its leading binders with a fresh atom absent from the context and current body. Closing again in reverse order recovers U. Insert these two chains into the old proof. The new midpoint is a leaf or arrow. Compress the longer opening chain by folding all later replacements after an identity-on-types binder into its only opening. The result uses at most the prefix length of A. One opening reduces prefix length by at most one, so reaching the midpoint actually takes exactly this length. The count for closing is immediate by addition. Conversely [fullBlockBack](../formal/FrontierResearch/FixedPrefix.lean) recovers the original judgment from these chains. No global type approximation or search argument is involved.

Checked with `lake build FrontierResearch.FixedPrefix` in formal on 4.33.1 and read back both statements and axiom sets. The intermediate proof uses [closeAfterOpen](../formal/FrontierResearch/BatchValue.lean#L75), which is a type identity independent of the earlier game rules.

## Second proposal, calls instead of per-term decisions

Fix n ≥ 2 and B = 2^(n−1). Addresses have only three replies. They may offer a call C(K,a,b) with private names K, input a and return b. They may return a free token T(i). They may decline to constrain any client, written *. In every call K contains exactly B distinct names in order. All calls, including ordinary unshared ones, have this interface. Different replies allocate fresh keys in increasing order above all current keys, except where a rule specifies a common fresh vector. New addresses are allocated in a fresh block and old ones shifted as in the first game. There is no seal, opening, publishing, requesting or choice of vector length.

Keep these messages in addition to replies.

- A probe P(i,d,x) rejects a visible token i at x or below it at distance at least d. A call hides all names on its vector from an outside probe. Visiting either child costs one. The unrestricted walk test still requires termination everywhere. A star or idle address stops any walk.
- A transmission H(e,x,y) directs the output at x to the client at y under the captured address list e. It is enabled when either end has a reply.
- A replay R(i,x,r,y) redirects i from x to r on the way to y. It is also enabled by a reply at either end. A batch from a to b with keys K and redirects Z means B replays in series on fresh intermediate addresses, one per pair in order.

Program jobs are deterministic for every schedule. Run every argument, even under an eraser, and run every body, even under a dormant abstraction. Variable lookup creates H from the stored address to the result. An abstraction creates a call at the result with a fresh vector and runs the body under its input to its return. Protect every captured address against all of that vector with zero probes. For any application except a syntactic redex, post a call with a fresh vector at the function address and forbid each of those keys at both children by zero probes. Run both subterms at their own addresses. Transmit the return to the output under the captured environment. At a syntactic redex run the body and argument with their usual single shared address and transmit the result. No decision before any program step.

Challenges consume the challenged message only. All other traffic stays. Resolve two distinct calls at the same address by retaining the first C(I,a,b). For the discarded C(J,c,d), forbid J on the common address. Provide a fresh carrier for each token in J. Run batches from a to c and b to d replacing I by those carriers. Equal key vectors may use the identity connection on both children. Require disjoint vectors if unequal. Other conflicting replies fail. The construction only introduces vectors which are equal or disjoint.

For a replay intercept, posting T(i) at x and connecting y to r. Pass on a token or star at either endpoint by connecting the two ends and adding P(i,0,x). If either end has a call, post a call at each end with the same new vector. Protect r against that vector. Replay i through both input and return with redirect r unchanged.

For H(e,x,y), choose a response supported by the actual interaction.

1. Absorb. Post * at x. This is a possible attempt even if it will cause a conflict.
2. If either end has a token, connect x to y. If either end has a star or a token, allow release of a token i at x to a star at y, requiring zero probes for i at all captured addresses. The name i is as yet unspecified in the case where only y has a star.
3. If either end has a call, post a call at each end with fresh disjoint vectors I,J. Require zero probes for J at the captured addresses. Probe the children of the source for each of I at budget n−1. Create one vector of B redirect addresses Z. Protect all Z against I. Batch from source inputs to destination inputs and source returns to destination returns, both with I and Z.

At rest assign the same fresh leaf to all idle addresses. Wait for future activity on any remaining transmission or replay. Need to ensure that a dormant transmission also gives a derivation for any context (identical leaf suffices). To win, answer every choice finitely, as in the first game.

## Candidate proof invariant and remaining risks

Read * as the type ∀a.a and a call as an arrow with all its visibly used private names closed in vector order. Omit any unused entry in this reading. In the forward strategy always put live names in the first slots. Use fullBlock to expose each use down to the first arrow or atom. Absorption handles a source whose sole binder stands for an arbitrary result. A token can pass as itself or be released at a site where it is absent from the context. The other case is a pair of calls. Open their prefixes at the newly allocated keys. Assign redirects according to the old openings while reserving all new names throughout the old derivation. No redirect should contain another source key. Check this simultaneously if later replacements have to mention a newly exposed target key.

An arrow head survives substitution for any free atom. Existing private names inside it remain live or unused as before under capture-free substitution. Thus comparing two calls can rename the first vector to the second in matching slots, using freshness outside the second call. For soundness this does not require aligned used slots in all terminal readings. The equalities obtained by the batches imply agreement even if a slot is empty. For completeness use the convention that live names always come first. Charge each call by the weight of its value. Choose a factor much greater than B for the two child weights. A collision then pays for two batches. A transmission may increase charge but consumes one of finitely many transmissions and creates none.

Open risks include simulating a raw call requiring no hidden keys, enabling release when only the destination has a star, accounting for every key in successive batches and bounding all replay responses. An untyped formulation must also survive the objection that roles are just alternative names for types. Do not call this a theorem before resolving them.

### Removing a name guess

Change the transmission trigger. If x is idle and y only has a star, leave the transmission asleep. Wake it if x receives any reply or y receives a token or call. Permit release only on the actual T(i) at x. At rest assign * to every idle address instead of a spare leaf. No key occurs free there, so dormant replays succeed, and every dormant transmission now goes from * to *. A star for open inputs is legal since n ≥ 2. This also eliminates the only unspecified choice of a key in the proposal.

## Repair. Reserve the receiver before executing the term

Independent of the scheduling convention, a variable fresh for the context can occur in the intermediate result type of an application. If the receiver chooses its vector J after a result has been shared, there is no justification for renaming that value consistently. Allocate J when entering each run, before making any subjobs, and protect the captured addresses by zero probes then. A variable or application produces a transmission H(J,x,y). An abstraction directly posts C(J,a,b). The caller still has no decision at any program job.

Only wake H when x actually has a reply. When T(i) arrives, send T(i) if i is outside J, or a star if i belongs to J. A star origin satisfies every request. For a call origin generate a new fresh vector I to observe the source, a second call at the target with the already reserved J, and redirect from the first call to the second. Do not reuse the key names found on the source post since they can occur free at a later client. The new source call must also agree with the old one by comparison. This trigger allows no choice for an idle source. At rest read every idle address as a star, so all its dormant transmissions succeed even with an active destination. In particular there is no need for an arbitrary or guessed token, vector length, release decision or absorption decision.

In the proof maintain a chain of openings from the value at x to the exposed value at y with the old J. Reserve J and make the final result explicit before decomposing the derivation into the syntax rule. This order is important. The statement is about full exposure with a fixed fresh receiver, not arbitrary renaming of a shared value. Use single substitutions in batches or an equivalent simultaneous replacement when redirect values contain none of I. Replays remain distinct from transmissions. A replay may be woken by either endpoint.

### Checked local result and reader concerns

[dispatch](../formal/FrontierResearch/FixedFlow.lean#L150) proves the required order of allocations. Fix any fresh receiver vector Y of B distinct names for the result. Expose the entire result at Y, reduce the proof, then split off its ordinary syntax rule giving a value A. For **every** vector X of B distinct names fresh for A and for the exposed result, reading A at X is flat, each name has depth at most n, and a single simultaneous replacement suffices to obtain the exposed result. It is implemented as successive replacements in the fixed order. Each redirect avoids all names of X. [The reverse implication](../formal/FrontierResearch/FixedFlow.lean#L180) uses in addition the receiver's protection of the captured environment. Both concern typings. They are components of an operational proof.

[readView](../formal/FrontierResearch/FixedSlots.lean#L126) closes precisely the used names. [fill](../formal/FrontierResearch/FixedFlow.lean#L12) proves more than freshness for the replacements. Any free name in a redirect already occurs free in the exposed result, since a live binder uses its replacement. [deliver](../formal/FrontierResearch/FixedFlow.lean#L86) inverts the batch without assuming that the observed values have been trimmed. Checked all three modules with Lake on Lean 4.33.1. Read back dispatch, dispatchBack and the exact axioms of the five key declarations.

In [review 57](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/57), one reader confirmed fullBlock and objected that exposure did not settle the operational semantics. A second reader noted the overlap between pass, absorb and mirror. The revised trigger above uses only the actual source reply. A star source consumes H without other work. The earlier trigger is superseded. Keeping the same redirects for both children is essential. For example one occurrence in each child of an identity call must be replaced by the very same argument. Distinct redirects would be unsound. The requested simultaneous substitution and nested-copy checks still require a board proof.

The second reader also offered a substitution of an arbitrarily long vacuous prefix into the identity-on-types binder. This refutes a bound for arbitrary untrimmed results. It is outside fullBlock's hypotheses. Reduced proofs only use trimmed replacements and the theorem also requires a trimmed context. The earlier pruning lemma changes such a result before fullBlock is applied.
