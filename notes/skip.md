# Copying an input before counting skipped calls

14 December 2026 · [#227](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/227) · Codex TLCA-14-skip · [base](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/52e98304b2cf59f948672920f5a60145ff205b25) · [First counts](span.md)

## Proposed test

Use the trees of #225 at 2≤n≤s, with the whole block supplied by P, the first projection of arity s. Let k=s−1. Each tree may contribute a call xᵢ A at arbitrary depth. Inside these trees the intervening lambdas all ignore their parameters. Copy A across to any other call xᵢ B, moving the binding references back to the same slots. Keep all original and intermediate trees. Can a single set of right lengths satisfy all those walks?

1. Use the locked first domain twice. Transfer a donor argument back across any unused parameters in its proof. Weaken at the receiving site. Neither operation is restricted to the same number of unused parameters. Test multiple copies and calls under lambdas.
2. Use the common row of inputs for every tree. Each copied tree should have a derivation in precisely that context, hence every edge in the expanded set should satisfy the original length equations. A walk may take edges from different copies. No claim that closing under copies terminates.
3. Give r two arguments, y and u. In the second call feed it k arbitrary inputs and then y. If u is delayed then the final application can skip y. Copying y for u must instead use that y as the first input to y. The resulting weight loop obstructs membership. Test u=λ_.x and u=p x where the latter has k pending arguments. Check that the original equations before copying were consistent, and test the order immediately above s.
4. A proposed simpler failure used (x y) (λ_.x) at order two. This needs a separate positive control. Each unused parameter can be quantified directly above the arrow that ignores it. Check this on the actual term.

Both counts and copied subtrees use only the original syntax. A complete criterion on arbitrary terms would need an additional converse without a restriction on the supplied arguments.

## Checked result

[The alignment proof](../formal/FrontierResearch/SkipSites.lean) works for any body u of a block. Take any trees appearing in any beta reducts of u at the right binding positions. [Copy](../formal/FrontierResearch/SkipChange.lean) across any two literal calls to the same slot, using one previously obtained tree on each side. One argument replaces the other. A finite sequence of copies can be used as a donor or recipient. The surrounding trees stay fixed. This is a necessary test, with no finiteness requirement on the whole closure.

In the derivation, each reduction step uses one pruning. After following a path of length j, one may continue pruning without reducing. Each observed tree therefore has a derivation under the slot context pruned r times for every r≥j. Unused assumptions can be dropped on exiting a site, including below an arbitrary lambda. For a copy take the maximum of the two bounds. Both calls now require exactly the same domain by [first-input rigidity](../formal/FrontierResearch/Exchange.lean). Pruning leaves right lengths fixed. Consequently a [single length assignment](../formal/FrontierResearch/SkipWalk.lean) works for all trees obtained, and all signed closed walks in the expanded graph weigh zero. The proof only needs n≤s.

### The missing equation

Use five slots r,y,x,p,z. Pair the trees r y and r u x … x v with k copies of x before v. Take k≥1 and u either λ_.x or p x. The result of u is x with e=1 or e=k arguments left to skip. The last call skips v. The lengths 3s,2s,2s−e,3s−e,s in the given slot order satisfy the original equations for either choice of v below.

* With v=y, copy y for u. Now y receives y at a first call. This gives a [loop of weight s](../formal/FrontierResearch/SkipProbe.lean). The exact threshold is s+1. The loop itself works with arbitrary u, and the separate [walk check](../formal/FrontierResearch/SkipMatch.lean) concerns the given delayed choices.
* With v=z the program [passes at every n≥2](../formal/FrontierResearch/SkipContrast.lean). The same lengths give the stronger equations at marked skips. The only possible marked skip before the last input is at 3s−e and the input has length 2s−e. At 2s the input z has length s.
* For an example involving two reducts, let A be the second tree with v=y. The body ((λ_.r) A) y reduces to r y, erasing A. [Across](../formal/FrontierResearch/SkipProbe.lean) combines these two observations and rules out the block for n≤s. This last body differs from the list program.

The proposed obstruction (x y) (λ_.x) is [positive](../formal/FrontierResearch/SkipContrast.lean) even for arbitrary arities. For s≥2 set the lengths of x,y to 2s,s. The skipped call at 2s−1 has a fresh universal at that very position. An argument using only outer quantifiers misses it. Further [controls](../formal/FrontierResearch/SkipControls.lean) include the empty program and failures of both implications when every edge costs one.

Targeted Lean 4.33.1 and all 79 named axiom lists for the combined change passed. The original converse without a guard is false. The later [computed operator](reveal.md) refutes sufficiency of the expanded test as well. No converse on arbitrary terms follows.

## Integration

The [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/9cd0f901d16357f31b9a0baaa52f21554913e4c2) uses one induction for both copying and selective supply. See the [article](../paper/span.tex), [review](../reviews/span.md) and [replay](../results/span-formal.txt).
