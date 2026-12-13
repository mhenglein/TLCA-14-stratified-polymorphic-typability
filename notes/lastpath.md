# Older-width paths with one additional copy

13 December 2026 · [Investigation #177](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/177) · working note

## Route before formalization

Start with `j=0`; retain the general `j` statement only if the same proof
survives without a new indexing lemma. For `n=k+2`, inspect a root
`Width.Path` copy whose width is strictly larger than the old width `j+1`.
The order and supplier-arity guards force the copied call to have exactly one
selected argument and `k+1` trailing arguments. Thus its target is the whole
long call, with the pending final identity erased to the fresh free slot.

Classify the source and target paths in the original `Used.body`: the source
is either the `h dummy` call in the long branch or the `h (payload t)` call in
the short branch; the target is the complete long call. Prove the corresponding
base target typable using `Used.offer`, `Used.cheapPort`, the universal typing of
`payload`, and the bottom-to-answer dummy. Lift the result through `Thin`.

The required invariant is: at every old-width path and every order `n≥2`, each
visited term is either a `Thin 0` erasure of the initial term or `Typable n`.
The existing `Width.stable` theorem handles copied widths below `j+1`; this
note covers the larger-width branch. The intended controls are the one-spare
transfer and its `LastSlot.exactAt` contrast: the old wider path reaches the
erased pending-identity target, while `D D` remains unreachable by the old
width invariant.

## Original handoff (preliminary)

The scratch development has checked the structural ingredients needed first:
`Thin` paths pull `Redirect.Call` paths back to the original term, scoped
subterms cannot contain a source or target call, and call spines determine the
number of arguments. The remaining proof work is the source/target path
classification and the explicit `Deriv` for the erased target. No claim of
completion is made until those declarations compile in the targeted Lean
build.

## Gap at handoff

The source/target lifting must preserve the path shape through `Thin`,
including the `body` constructor. A direct induction requires either a paired
path relation or a proof that body descent is impossible for the two scoped
branches. After that, the target typing derivation must be checked with the
one-command build specified in the issue.

## Checked resolution

The draft above records the first reader's route. Its scratch claims were
unavailable after interruption. The lead independently checked the following
argument with new Lean modules, on the original #175 proof base. The path
invariant in the draft needs **n ≥ k+2** if all widths are allowed.

Let b = j+1 be the number of initial identities in H = Used.program j k M.
Let w be any fixed width, including zero, and n ≥ 2. Use exactly the older
[paths and exits](../formal/FrontierResearch/WidthPath.lean), including
arbitrary erasures, redirection, exchange, the original transfers, strong
reduction, descent and forward distribution.

**Result.** A path from H of width w followed by a single exit can end in
a nonmember iff w ≥ b+1, n ≤ k+1 and M is a nonmember at n. For M = D D,
a path reaches D D iff the two numerical conditions hold.

1. By the earlier [short-width theorem](../formal/FrontierResearch/WidthExact.lean),
   w ≤ b makes all exits pass. For wider paths suppose n ≥ k+2.
   Before the first move leaving erasures, a transfer can only occur at
   the root, because both original operands are normal. The erased supply
   still has at most b+k+2 lambdas. An old transfer moving more than b
   inputs must erase at least n−1 ≥ k+1 more. Thus the only possibility
   is equality throughout, copying b+1 and erasing k+1.
2. A [row](../formal/FrontierResearch/LastPathRow.lean) starts at p with
   closed arguments. Erasure cannot create a new use of p, since the
   replacement is free. A surviving call in a row cannot be longer than
   the row. At equality it must be at the root. In the [original body](../formal/FrontierResearch/LastPathSites.lean)
   the two rows have lengths b+k+2 and b+1. The whole body is itself a call
   of length b+k+3. Hence the only target is the entire long row, and the
   source is one of the two prefixes ending at V or U_M, up to erasure.
3. In either case the [changed program](../formal/FrontierResearch/LastPathTyping.lean)
   passes. Type z at P, the common identity scheme, and each h at P → P.
   The new final argument can take P → bottom. The k earlier holes take P.
   One variable of type bottom suffices for all of them. Both V and U_M take
   bottom and return the shared answer scheme, even for an arbitrary M.
   Erase any further positions by preservation. The pending identity was the
   only obstruction to giving the final argument this type.
4. By induction [every reachable term](../formal/FrontierResearch/LastPathBound.lean)
   at n ≥ k+2 is thus either one erasure or already a member. All exits from
   erasures pass by the old proof. Conversely if the two numerical inequalities
   hold, one transfer can leave the identity in place. Contract the root and
   reduce under the closing lambdas to expose M. Membership of M suffices
   for membership of H by Used.exactAt, hence for membership after all moves.
   These give [both implications](../formal/FrontierResearch/LastPathExact.lean).
   At the loop one further root contraction still gives the loop, so reaching
   it would also give a failed exit.
5. At n = k+2 the one-spare rule from #175 retains that identity. Just after
   its transfer and one root contraction the result has exactly the same
   answer as M. This includes j=k=0 with a free slot and with D D.

Five Lean 4.33.1 modules compiled serially with isolated dependencies.
All 29 named axiom reports used subsets of the three permitted axioms.
Combined replay, independent review and publication are separate.
The conclusion concerns precisely the old path relation. It places no
restriction on what an arbitrary joint question about the current term
can detect. In particular it gives no impossibility result for #111.
