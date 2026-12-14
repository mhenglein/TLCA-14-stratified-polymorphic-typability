# Rigidity inside delays

14 December 2026 · [#258](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/258) · [base](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/f5694a5f23645ee5ac8ff2da0b21af3a4644198f)

To test the proposal in [#255](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/255), follow d arrows down the right path and take the next domain, retaining every encountered quantifier. Suppose a trimmed type C admits δ^d P_s with s≥n. Prove by induction on d and the number of leading binders that every free atom of the selected domain occurs deeper than n in C. At the same time prove the exact length relation when that domain has at least n arrows on its right path. Open leading quantifiers at a fresh atom, keeping a supplied name fresh for that opening. At an arrow remove the unused assumption and recur, using firstLocked and exposedFirst for d=0.

For a permitted first opening use the bound on the freshly opened atom. Its absence from the selected domain makes the substitution immaterial there. Thus the length of that domain cannot change. Finally two delayed projections using a common long domain have the same arity. This is a local ingredient only. It does not claim a characterization for all lists.
## Result

[Inversion](../formal/FrontierResearch/MixedLockDepth.lean#L25) proves both bounds. In the universal case the induction opens at a fresh atom. Closing that atom cannot add any free occurrence. At a delay the right branch carries all free occurrences of the selected domain into the whole arrow, increasing every positive depth. The measure is lexicographic on the number of delays and the number of leading quantifiers.

[Rigidity](../formal/FrontierResearch/MixedLockExact.lean#L8) preserves the selected domain itself, including inner binders. Indeed the atom replacing the leading binder has depth at most n in the whole opened type. Inversion excludes it in the domain. Closing it again shows that the original bound index was absent there. Consequently every substitution gives the same domain. [Uniqueness](../formal/FrontierResearch/MixedLockExact.lean#L29) now compares the length equations at a long position.

[Control](../formal/FrontierResearch/MixedLockControl.lean#L14) at order three uses H with three arrows and domains and result O. The type ∀a.a→∀b.H→b→O→H admits δP₃. Opening the outer binder can change input zero, yet it cannot change input one. The latter is below the reverse threshold. The type excludes δP₄. In contrast the short input of [the earlier example](mixed-pair.md) permits unequal arities.

All four new files passed single-worker compilation on Lean 4.33.1. The nine theorem inventories use only propext, Classical.choice and Quot.sound. The next test concerns the input of a computed operator. It must transport this length information into the part that returns the input.
