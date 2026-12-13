# Paper on interrupted copying, 13 December 2026

Issue [52](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/52). Base `308d9a46f73ebfbb64d57cfec8f1ea759f11e712`. Prove the equivalence to the displayed TLCA rule by giving the machine first, valuing arbitrary boards in both directions, then simulating and inverting jobs. Test the rules at D I, at a shadowing seal and on an ignored loop. Expose the quantifier choices and scope. Link to exact declarations at [the combined proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/5d110b586cc7beefa2b9efd10da80e9e23a14402). The article is independent of the earlier colouring argument.

Rebuild with `tectonic -o output/pdf paper/game.tex`. Inspect every page rendered by Poppler and verify PDF link targets against the pinned declarations. A separate reader must see the paper before proof sources. Preserve any objection on whether the notion of observation is sufficiently independent of inference.

## Review follow-up

The [first reading](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/7297fe2d2f32d621e8dd9659fda2e3a741031ca9) requested a numerical trace, the order-two lower bound, the treatment of arbitrary open contexts and both invariants. Six pages now give the main argument. Three appendices give the additional detail. Tectonic rendered the revised paper without warnings. All nine pages were inspected, including revised pages and all 29 links to Lean declarations checked against the combined proof commit. The working copy of the article is a separate branch. Its commit is not a substitute for the audited proof revision.
