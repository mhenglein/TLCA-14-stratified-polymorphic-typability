# Inlining a shared projection

15 December 2026 · [A037](../research/approaches/A037.md) · [Manuscript](../paper/inline.tex) · [PDF](../output/pdf/inline.pdf) · [Issue and handoff](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/269#issuecomment-7691930917)

## What was integrated

From [main at 30db25a](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/30db25a78eab2fd31d4beec67cd19e93fe8fb3d2) we integrated [8ca705a](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/8ca705a34afcaae1ed2190abc2b6150e97789d9f) once. That checkpoint already contained [#267 at a8394c0](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/a8394c065cd14c8a3b2c4f67d2ae6eb91e8e865d). All eight Lean files match the draft byte for byte. [6ef01eb](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/6ef01eb338a848f54a35ec3885fa7646dcd9e5da) adds the scan, its connection to the rewrite and the combined audit. The approved problem and the earlier formal statements are unchanged.

Two independent Codex readers checked separate questions. These are internal reviews. The [original display](https://tlca.di.unito.it/opltlca/opltlcasu21.html) governs the result. We could not verify the full 1994 journal version. See the [source history](../sources/README.md) for the order-one conflict and the earlier inference work.

## Source and proof review

The formal reader compared [level and elimination](../formal/FrontierResearch/Syntax.lean#L56) with the display. Measure a free occurrence in the quantified body, adding one per enclosing arrow in either branch. Quantification adjusts the reference index. An absent occurrence costs zero. The check on opening is at most n and the replacement type is arbitrary.

- [C127](../research/claims/C127.md). The first application is compulsory even for the identity. The scan resets at an argument or lambda and follows the original binding under shadowing. A hit with a first argument and j more uses j≤k≤j+1 for k=s−1. Conversely, collect pending arguments on descent, take the shortest legal group and reattach any excess. [All groupings give the same term](../formal/FrontierResearch/SmallCallsGuard.lean#L119). This proves an exact domain for the relation. It makes no claim about the necessity of that domain for other transformations.
- [C128](../research/claims/C128.md). The forward direction contracts the outer redex and only the first application of each exposed projection. In reverse, [peeling](../formal/FrontierResearch/SmallCallsRead.lean#L41) retains a derivation for every skipped input. The closed selector costs s+1 at its first opening and two thereafter. Inserting it respects lookup and freshness even under a used binder. [Restoring a call](../formal/FrontierResearch/SmallCallsRestore.lean#L8) needs exactly the cases k−j=0 and k−j=1. The latter recovers the domain of the last unused abstraction before replaying generalizations. Membership is preserved in every one-hole context, including capture at the hole.
- [C129](../research/claims/C129.md). For s=j+2 and n≥0 the first example leaves one argument missing at each use. At n≤s stripping the trailing inputs gives the [return obstruction](../formal/FrontierResearch/RecallExact.lean#L42). For s=k+1 and n≥2 both calls in the second example are full. Below or at the threshold, [exchange](../formal/FrontierResearch/SmallBoundaryFull.lean#L25) exposes D Pₛ, which [fails](../formal/FrontierResearch/Trees.lean#L142). Each transformed term is typable across its stated range. In both cases n>s gives the original by the converse. These are counterexamples to a weaker uniform order bound.

The reader raised one scope concern. The general length inequality of Lemma 4.1 has a paper proof. The verification section now identifies the formal fixed-domain results separately. Lean proves both sharpness propositions directly.

## Independent first reading

A separate reader reconstructed the argument from the problem and paper before the static comparison with Lean. They recovered the count max(1,s−1), the cost k+2 and the need to recover the last missing domain before generalizing. They checked that [guardIff](../formal/FrontierResearch/SmallCallsGuard.lean#L95) connects this count to the inductive relation and that [exact](../formal/FrontierResearch/SmallCallsExact.lean#L19) quantifies over all contexts. They confirmed the full-call boundary separately and independently requested the same distinction for Lemma 4.1. The paper and [C127](../research/claims/C127.md) restrict semantic use of the recursive function to inputs passing the guard.

The reader queried whether Proposition 4.2 restricted the Lean range. We checked the conversion explicitly. Lean quantifies over natural j and n. Since s=j+2, this is exactly s≥2 and n≥0 in the paper. For Proposition 4.3 the conversion is s=k+1 with n≥2. There is no negative instance for s=1 in that range. No objection to either equivalence remains.

## Relation to other results

[C120](../research/claims/C120.md) relates graph closure to a reading. [C121](../research/claims/C121.md) restricts domains under a long parameter path. [C122](../research/claims/C122.md) decides compiled entries with outer arities at least n. Our rule applies to a supplied projection of arity below n in arbitrary syntax and yields another term, with no compilation premise. It need not leave a compiled entry.

[C125](../research/claims/C125.md) treats λx.x R₁ … Rⱼ on delayed inputs and retains the Rᵢ. Here the unused binders are in the supplier and the inputs are unrestricted. The identity coincides at j=0 and s=1. [C123](../research/claims/C123.md), [C124](../research/claims/C124.md) and [C126](../research/claims/C126.md) test the former path and graph conditions. None decides arbitrary suppliers. [Q002](../research/questions/Q002.md) remains open.

## Checks and limits

The [controls](../formal/FrontierResearch/SmallCallsGuard.lean#L137) cover shadowing, a used local binder, an omitted first argument, a lambda cutting off a spine, and a bare occurrence nested in a skipped input. [Additional proofs](../formal/FrontierResearch/SmallCallsTests.lean#L37) include nested identity calls, local and free variables, and a skipped Ω. Deleting Ω would accept a failing term. No claim moves skipped terms into separately checked environments.

The draft contains 26 theorems across six SmallCalls files and 13 across two SmallBoundary files. The guard adds 11. We compared all 50 names and modules against [the inventory](../formal/audit.json) and their individual [Lean queries](../formal/AxiomAudit.lean). Six use no axioms, nine use only propositional extensionality, 21 add quotient soundness and 14 also use classical choice.

[Clean verification](../results/inline-check.json) at 6ef01eb passed under Python 3.12.5 and Lean 4.33.1 with one Lean thread. All 81 tests and four scheduled E001 examples passed. E002 was unscheduled. The [formal run](../results/inline-formal.txt) checked 3,221 exact inventories and 529 modules including fresh kernel replay. We matched the 1,086 source hashes to the proof revision and checked the 541 formal inputs excluding the README against the publication. The infrastructure warnings concern six standalone Lean entry points and the length of STATE.md. [Commands](../docs/reproduction.md#inlining-a-shared-projection) · [Publication checks](../notes/publication.md#when-can-a-shared-projection-be-inlined)

The next specific question is whether the inverse works with two parameters still missing. Generalization can occur between the last two abstractions. Neither boundary example rules out an improved argument count.
