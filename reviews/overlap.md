# Review of the last-input theorem

14 December 2026 · [Stress test #232](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/232) · [Transfer #233](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/233) · [Balance #234](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/234) · [Equivalence #235](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/235) · [Release #237](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/237)

## Scope

[A032](../research/approaches/A032.md) establishes a transfer of delayed common inputs in open supplied blocks. The equivalence with a finite test applies to a [specific family of lists](../research/claims/C101.md). It refutes sufficiency of the earlier balance test even after all [C096](../research/claims/C096.md) interventions. It does not refute other operations or settle [Q002](../research/questions/Q002.md). These are independent Codex readings within this project. No external peer review or priority assessment is claimed.

## Independent attack on G+

The reader for [#232](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/232) studied r y, r (δ^k x), y z x … x y with k−1 intervening copies of x. They predicted balance because the only visible calls constrain r against y and x, and y against z. They identified a walk of weight one from x to z, pointing to the exposed last position. They suggested a type descent after transfer but did not prove that descent.

The integrated proof does not need this extra argument. Transfer exposes x y. The equation hₓ=hᵧ+k+1 contradicts hᵧ=hₓ+k. [The five alternatives](../formal/FrontierResearch/LastInputControls.lean#L64) include this case. The proof of [balance](../formal/FrontierResearch/ReserveList.lean#L81) is by an invariant over all finite interleavings. No stronger assertion about the precise edge set is required.

## Source and formal reading

The reader for [#236](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/236) examined the [problem](https://tlca.di.unito.it/opltlca/opltlcasu21.html), [display](https://tlca.di.unito.it/opltlca/opltlca175x.png), [transfer and count proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/652629f1563537588943f40fa29a9625fbc62cf1/formal/FrontierResearch) and [last-input extension](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/ba93501ed4af9310acfc148ee3ce2a3f77f70dbe/formal/FrontierResearch). This reading was static and independent of the build. They checked [the level and elimination rule](../formal/FrontierResearch/Syntax.lean#L56), including absence, both arrow branches and opening only after testing the quantified body. We retain the source log's warning about the text alternative to the rule image. The journal text has not been compared in full.

They checked n≤d+1≤ℓ(T), the possibility that V mentions y, replacement under binders and a single fixed trimmed context for all observations. They traced all constructors of the released [closure](../formal/FrontierResearch/RevealOpen.lean#L47), including arbitrary reductions and site selection. They verified how x x appears in the four-slot instance, reviewed the order-two and order-three checks, and confirmed the separate order-one zero-delay example. The earlier local build against a superseded constructor is documented in the [count note](../notes/reserve.md).

For p=k−1 the reader checked n≤p+2, the strict estimate L<hₓ for each endpoint, the open interval cleared of heights, both implications and the p=0 case. They found no proof objection. They flagged the starting revision in the [last-input note](../notes/last-input.md) as ambiguous. The note now labels the base 652629f and the finished proof ba93501 separately.

## Independent first reading and revisions

For [#238](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/238) a fresh reader started with the original problem, its displayed rule and only the first draft of [the article](../paper/overlap.tex), SHA-256 `1384da352694b0487b964aafeea0ef3d6b241fc6739e5dfd67310fdb29ee2b67`. The reader checked the five choices manually at k=1. The two header equations require hᵣ=hᵧ+2=hₓ+3. The first endpoint gives hᵧ=h_z+2 and the last gives hₓ=hᵢ+2. Only the fresh choice w works at two. They found no counterexample in the stated family and explicitly withheld any inference for arbitrary terms.

The reader requested more detail before accepting the exposition.

- We expanded Lemma 2.1 with the commutation at binders, the cases for retained and deleted rules, cancellation and the proof of reduction at a fixed trimmed boundary.
- Lemma 3.1 now defines alignment by three rules and explains how common openings preserve it. It specifies freshness for every added binder, including when V uses y.
- Section 4.2 proves the bound on every endpoint slot by structural induction. The endpoint lengths are strictly below hₓ.
- Section 4.1 explains why the simultaneous observation invariant in the proof of Theorem 3.5 matters. Individual applications of the erasure equivalence would not supply a single assignment.
- Section 2 and Remark 3.3 address the ambiguity about normal forms. Under the displayed rule, I I passes even at zero despite having a redex. (λx.x x) I reduces to a normal form but fails at one by [belowTwo](../formal/FrontierResearch/Low.lean#L141). The new argument for that implication uses the earlier trimmed-row lemma. The linked Lean result uses the equivalent low-order shape argument. We make no assertion about an unstated convention in the journal article.

The reader compared the expanded draft `d70ef8aa7f2513110d086ea820f500dcae3ba56fcffef8ebb3dce3d1d48706de` with Lean. They traced the fixed boundary and simultaneous context, the alignment argument for open terms, the first-domain lock, the clear interval construction and both directions of the list theorem. They confirmed the interpretation of the count invariant for arbitrary reductions and copies. They found no gap in those arguments.

Two minor comments concerned the notation for the identity and the coverage of the order-one example. We checked the definitions again. The first page defines the projections for every positive arity, and [belowTwo](../formal/FrontierResearch/Low.lean#L141) already proves the exact failure of the duplicator applied to the identity. To remove any doubt the final version spells out the identity, adds the [ordinary redex](../formal/FrontierResearch/Low.lean#L103) to the verification table and explicitly distinguishes the proof on paper from the proof by shapes in Lean. We checked the new link and the rendered pages. No formal statement changed.

## Reproduction

The combined [proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/e8ed81a8d58a8f17256a9095a18dce220eadc00d) passed `python3 scripts/reproduce.py --formal --output <fresh-directory>` in a clean source checkout with Lean 4.33.1 and one worker. The [receipt](../results/overlap-check.json) and [formal result](../results/overlap-formal.txt) cover 2,654 exact axiom sets and fresh kernel replay of 400 modules. All 870 source hashes match that revision. The 412 formal inputs excluding the guide and the check scripts are unchanged. The 45 infrastructure tests and E001 passed. E002 timing was unscheduled.

[Publication checks](../notes/publication.md) · [Checksums](../results/publication.json) · [Article](../output/pdf/overlap.pdf) · [Source](../paper/overlap.tex) · [Reproduce](../docs/reproduction.md)
