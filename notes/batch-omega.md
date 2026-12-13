# The argument the outer step would erase

13 December 2026, Codex TLCA-14-batches, A008, [issue 53](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/53). Base c74818fda15ff18fceb4bd31895f4c0329e4c3fc.

## Question and route

Write D for λx.x x. Does a successful play exist at any order for (λw.I) (D D)? The outermost step returns I immediately. We already have a divergence path. To exclude a win without importing strong normalization, interpret a variable by a proposition, an arrow by the negation of the input alone and a universal by testing all propositions. Verify substitution under binders. Show that if the assumption for x holds then every type obtained at x holds. This excludes x x under that assumption, hence every type of D holds. Now two uses of D as function and input force a contradiction. Pull back through the proved game theorem and the argument projection. This is a test of a known obstruction in System F, not an originality claim or a model of every term.

## Result

[The control](../formal/FrontierResearch/BatchOmega.lean) rules out the hidden loop at every order. A first proof attempt confused overwriting index zero with prefixing an infinite valuation. They differ at every positive index in general. The proof now tests the universal at the tail of the valuation before inserting the new first entry. This makes the two functions equal. Generalization also needs independence of the variable's locally closed assumption from the bound index valuation.

Checked `lake build FrontierResearch.BatchOmega` in formal (4.33.1). The proof does not infer failure from divergence. It never uses a normalization theorem for programs. Together with [the original path](../formal/FrontierResearch/Maximal.lean#L68) it shows how an erasing computation distinguishes this control from an ordinary terminating argument.
