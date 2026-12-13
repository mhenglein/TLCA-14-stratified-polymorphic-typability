# Independent review of first-argument descent

13 December 2026 · [A017](../research/approaches/A017.md) · [C045](../research/claims/C045.md) · [C046](../research/claims/C046.md) · [Integration](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/134)

## First reading before Lean

The [paper reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/136) started with the [original statement](https://tlca.di.unito.it/opltlca/opltlcasu21.html) and then the new LaTeX manuscript, Git blob `81663e9641938aa62ac2631fc3f8a65b811c4d2d`. This was a fresh agent with no Lean, notes, earlier reviews or builds. The reader recovered the two units for an entered lambda, the bound j+2 ≤ n, the common height max(j,l), the selector split and the all-order obstruction for X = λf.λx.x f. The first reading singled out D I and D X as positive order-two controls. It correctly limited the converse to the stated family.

The reader asked for explicit n and k, details on proof normalization, the invariance of the first domain, replacing the first argument and the inequality at p p. We expanded [Sections 2 and 3](../output/pdf/descent.pdf#page=2) with the rules, freshness and substitution arguments, induction through the projection and the full call, and the role of the argument occurrence of p. Section 4 proves the common-input formula for every n before invoking the selector lemma. The abstract now calls the result partial.

Two objections needed separate checks.

- The suggested shortcut from the printed assertion about order-one normal forms is unsound. [I I works at zero](../formal/FrontierResearch/Low.lean#L103) and is a redex. We kept the implication at one and monotonicity from zero. The article gives the counterexample.
- The problem page cites journal volume 110. We retained volume 109 after checking [DBLP](https://dblp.org/pid/18/3340.html) and the [metadata evidence](../sources/README.md). Full comparison with the journal rules remains unverified.

In a second reading of blob `db85f5d066a5754602b21ead98eac16562bb7181`, the first reader accepted the endpoint repair and maintained that the reader needed a clearer dependency for the two calls, the pruning proof and the transport from the common type to an arrow. The reader also questioned whether the pinned links pointed at the final proof. We did not treat that reading as unconditional approval.

The revised [manuscript](../paper/descent.tex), blob `3b8651f894969395c3dfe0892e4df8282790c642`, points explicitly to [the shared case](../formal/FrontierResearch/Joint.lean#L101), [the independent case](../formal/FrontierResearch/Switch.lean#L143), [the one-way implication](../formal/FrontierResearch/Joint.lean#L60), [the eraser](../formal/FrontierResearch/Switch.lean#L31) and the detailed [joint reduction proof](../output/pdf/partners.pdf#page=2). It spells out transport one generalization at a time. B → C may itself contain quantifiers. It makes the source discrepancy and endpoint argument explicit. The pinned commit is exactly the audited proof, and the release contains no subsequent formal changes. Keeping that immutable link lets readers check the proof used here.

## Independent source audit

The [source reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/135) worked on [f1b2190](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/f1b21901f1be256389c50353ce4bf49b61682b50), starting with the primary display and reading the Lean sources separately. The audit checked occurrence levels, absence, substitution, both arrow branches, de Bruijn shadowing, vacuous quantifiers, context scoping and the ordinary redex. It traced the dependencies of the three new modules. No proof depended on the contact machine or colouring. No gap or unsafe declaration was reported.

- **PASS.** The first path moves under fresh binders by incrementing the tracked index. Only entry into a supplied lambda resets it. The lower bound works in subterms of arbitrary strong reducts, with no closedness or normality assumption.
- **PASS.** The second parameter cannot take either of the two variables first when sharing with I. The swapped example works at two separately. The selector threshold includes zero and one.
- **PASS.** The converse holds for the inductive grammar with arbitrary positive counts. The two costs may differ. There is no separate scoping assumption on the grammar. The upper proof gives actual derivations in arbitrary contexts, including the empty one. The observations on uniqueness of parsing and the comparison of zero cost sets are on paper.

The source reader rechecked the expanded selector, generalization and second-parameter arguments at `3b8651f894969395c3dfe0892e4df8282790c642` against the formal proofs. The reader confirmed the selector cases and synchronized contraction, and asked for an explicit restriction on replacements used to preserve reduced proofs. The final manuscript `f0bd19bc819e4166cbab5799241244836c39da22` now states local closure and positive binder levels at most n, precisely the [proper substitution](../formal/FrontierResearch/Replace.lean#L50) hypothesis. Only page three changed in the final render.

**Outcome.** Accepted for the stated partial claims. The first reader's reservations are preserved above. The added citations, detailed transport and separate source check address them. Neither reader certified an all-term criterion.

## Integration checks

The [proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/da500322ffd57cd92ec64dd769847148bdfec554) adds the umbrella import and the exact axiom inventory. The independent readers did not run the builds. The integrator checked both individual builds and the combined tree. From a clean committed checkout, `python3 scripts/reproduce.py --formal --output <new-directory>` passed with Python 3.12.5, Lean 4.33.1 and two Lean threads. The [receipt](../results/descent-check.json) records the infrastructure gate, E001 and the formal gate. The infrastructure log showed 45 tests. E002 was unscheduled. [Fresh kernel replay](../results/descent-formal.txt) passed for 200 modules with 1,488 audited declarations including the 24 new theorems. All 213 files under formal matched the receipt before editorial changes. At integration only its README differed. All 208 Lean files were unchanged. The same kernel is used for replay.

See the [archive and page checks](../notes/publication.md) for the PDF and source package. The arbitrary-term question [Q002](../research/questions/Q002.md) stays open.
