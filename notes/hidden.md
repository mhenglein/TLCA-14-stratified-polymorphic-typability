# A single hidden redex

13 December 2026 · [#137](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/137) · Codex TLCA-14-hidden · base da500322ffd57cd92ec64dd769847148bdfec554

## Route before formalization

Test whether one can hide the full order spectrum of any open term M below a chosen cutoff, using normal arguments and only one redex. Binding links remain visible. The aim is a reduction to an apparently simpler subclass. Such a reduction would not decide the subclass.

1. Close M by wrapping all free slots. This preserves membership at positive orders because an outside assumption can be supplied by the universal leaf. Inside that closed term, split every application F X into a F' X' using one new binder a. The result L is normal, even if M diverges. Taking a at ∀b.b → b lets us rebuild a typing of L at orders at least two. Giving a the value I recovers the closed source by strong reduction. Test under nested binders and shared uses of the one marker.
2. Let U = λa.λw.λs.s L. Put V = λa.λw.I and let P be the first projection of arity k+1. With I^k denoting k successive inputs, set R = (λp.(p V I^k I) (p U)) P. Both sides of the sole redex should be closed normal forms. The root step separates the two copies of P. After that, every state should work at one, and the computation should return I. U is a passive argument throughout.
3. If n ≤ k+1, exchange U and V by [C016](../research/claims/C016.md). The switched active use exposes U I and hence M, with no typing assumptions left on the switched terms. In the other direction, if M works then both inputs have type (∀b.b → b) → ∀c.c → (⊥ → ⊥). The projection can take them at that one type. The last ignored argument accepts any passive result at cost two. If n ≥ k+2 the projection can take the inputs independently even when M fails. Check k = 0, the equality boundary and a divergent M. The target is R works at n iff M works at n or k+2 ≤ n for every n ≥ 2.
4. A complete direct test must account for all these redexes, including the uncalled links of U. A negative statement requires specifying what information is kept. An algorithm can still examine all of R at once.

## Result

All four stages worked. With k trailing identities before the final I, the only initial step separates the projections. The left projection reduces to V after k+1 steps, then V I reduces to the eraser. The right projection can take just one step. Erasing it without that step gives a path of length k+4, including the first step. Taking its step gives k+5. The proof bounds every prefix and checks both lengths and the result I independently of any typing assumption.

[HiddenSplit](../formal/FrontierResearch/HiddenSplit.lean) closes the free slots and proves that the split term is normal. Applying the supplied term to I exposes the original under binders. A positive source lets each occurrence of the marker open the identity scheme at the actual operator type. [HiddenLock](../formal/FrontierResearch/HiddenLock.lean) proves the cutoff, [HiddenRoot](../formal/FrontierResearch/HiddenRoot.lean) proves that all strict reducts work at one, and [HiddenRuns](../formal/FrontierResearch/HiddenRuns.lean) proves the path statements. [HiddenExact](../formal/FrontierResearch/HiddenExact.lean) packages the universal result, including all open terms.

Take k = n−1. An arbitrary correct decision on these closed redexes would be sufficient on all terms at n. Thus a method that starts by contracting the root and only looks for failure in the contractum loses the entire question. The identity and the divergent term D D give opposite answers at every n ≥ 2 for this k. The same construction succeeds for either input at k = 0. This argument neither supplies a direct classifier for the redexes nor excludes a classifier that examines their full links jointly. In fact exchanging the two inputs before contracting the redex exposes the source. How many successive exchanges might be needed before a failure becomes visible?

Targeted build from formal with Lean 4.33.1 used `lake build FrontierResearch.HiddenExact`. All 45 new theorem axiom lists are contained in propext, Classical.choice and Quot.sound. The source transformation uses exactly the number of free slots read, which need not be bounded by the node count when an open input uses a large numerical index.
