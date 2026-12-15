# Review of moving one use out of an application

15 December 2026 · [#273](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/273) · [A040](../research/approaches/A040.md) · [Proof snapshot](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/4490713ae64e9ea410d666d9e481234004419b5a) · [Paper](../output/pdf/scopepath.pdf) · [Editable source](../paper/scopepath.tex)

## Direct paths and factorization

A read-only proof reader checked the shifts and single occurrence in [ScopePathWord](../formal/FrontierResearch/ScopePathWord.lean), the map to [C014](../research/claims/C014.md) and the split before the last block of function edges. The reader suggested aliases for the substitution and occurrence lemmas. We retained the existing names `plug` and `once` and linked them from the table. No build by this reader.

## Independent source and Lean reading

Another read-only reader compared the [TLCA display](https://tlca.di.unito.it/opltlca/opltlcasu21.html) and the [problem](../research/problem.md) with the pinned source. The reader checked absence, arrow branches, binder depth and the elimination threshold. The path relation shifts siblings and tracks a single occurrence, and the arbitrary outer context need not itself be free of binders. Both choices of final edge and the construction at each n ≥ 2 were checked.

The reader specifically examined [short domains](../formal/FrontierResearch/ScopePathFresh.lean#L45), [opening](../formal/FrontierResearch/ScopePathFresh.lean#L74), [freshness](../formal/FrontierResearch/ScopePathFresh.lean#L97), [marked replacement](../formal/FrontierResearch/ScopePathMark.lean#L56), [exchange and recovery](../formal/FrontierResearch/ScopePathRun.lean#L69) and the [order-two controls](../formal/FrontierResearch/ScopePathClass.lean#L76). No missing premise or mathematical objection emerged by inspection. The reader did not run the build. This reading covers the displayed system. The journal comparison remains unverified.

## Paper first

The independent mathematical reader first read the [original statement](https://tlca.di.unito.it/opltlca/opltlcasu21.html), project problem and the six-page draft (LaTeX SHA-256 `4a2def598072986ee901454f4579382599618288c000909e1da35319278ed621`) without consulting Lean or earlier reviews. The reader withheld approval. Although the order hypothesis appeared at the start of Section 4, the reader asked us to include it in both lemma statements. The reader also found the two replay arguments and the short-domain argument too compressed.

We added the level recursion, the typing of I I, a proposition listing the imported facts and a direct-position lemma. The proof now distinguishes generalizations outside the rebuilt binding from openings on its function path. Section 3 proves the closure and normal-term facts, writes the exchanged term explicitly and reduces it. Section 4 gives a result-branch example, the explicit opening invariant with the short case and the level lower bound, and induction back up through the surrounding applications. We also revised the title and explained where the new binder sits. These changes affect exposition only.

The same reader reread the revised eight-page manuscript (LaTeX SHA-256 `35f6a64784832d0997e03f3fe68677db392e2e558d5fc4632ff8547d28b3875f`) and approved the scope for release subject to formal verification. The reader reported no remaining substantive objection and requested a short explanation of the internally bound terminal variable. In the final text the integrator made explicit that the starting type is well scoped on its own, and changes to domains off the result branch cannot lengthen it. This is precisely [terminal](../formal/FrontierResearch/Spine.lean#L27) and [internal.opened](../formal/FrontierResearch/Spine.lean#L76). The reader did not review that last clarification. The integrator inspected the final pages and matched the proof links to their declarations.

## Verification and limits

The integrator ran the [clean check](../results/scopepath-check.json) on the proof snapshot. All 81 tests and four scheduled E001 controls passed, E002 timing was unscheduled, and [Lean 4.33.1](../results/scopepath-formal.txt) checked 3,400 exact axiom sets with fresh kernel replay over 556 modules. All 1,146 pinned file hashes matched. A separate [dependency traversal](../notes/scopepath-dependencies.md) included the 59 new theorems. The [bounded syntax check](../notes/scopepath.md) tests occurrence positions and substitution, without deciding typability.

The universal statement concerns a fresh binder, one use, and application edges on its path. The test term may be open. The witness pair is closed and serves an arbitrarily chosen finite interval starting at two. No stronger conclusion for a single pair over unbounded orders, paths through lambdas, or [general direct characterization](../research/questions/Q002.md) is claimed.
