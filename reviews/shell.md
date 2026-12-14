# Reading the arbitrary-root obstruction

14 December 2026 · [#209](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/209) · [Closed inputs #211](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/211) · [Release #213](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/213)

## Scope

At each n≥2, any strong normalization test of the stated kind must include one of six literal left sides for every j≥0 and k≥n−1. Even on closed programs a finite list cannot meet this condition. The six alternatives are necessary only. Ordinary substitution for the free variables of the pattern cannot introduce references to its own binders. Capturing holes, guarded schemes and other observations remain open.

## Mathematical attack

The [independent critic #210](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/210) found no direct counterexample. They judged the outline incomplete. In particular λa.X can match any nonempty unused prefix, regardless of a bound on the pattern. The critic also questioned the arity at two, the use of a theorem about closed normal partners, possible hidden arguments after substitution, expansion before beta and right-only slots.

- [Actual pattern inversion](../formal/FrontierResearch/ShellMatch.lean) permits the short lambda pattern. The [irreducibility theorem](../formal/FrontierResearch/ShellQuiet.lean#L67) precludes its use. An image may refer to surrounding binders outside the matched pattern. Every free slot on the right is substituted as well.
- The selector in [preserve](../formal/FrontierResearch/ShellProbe.lean#L22) has n−1 trailing identities. Separately, the [head variable](../formal/FrontierResearch/ShellProbe.lean#L72) has n−2 arguments. At two these numbers are 1 and 0. Only the [open balance lemma](../formal/FrontierResearch/HeadBalance.lean#L53) is used, after establishing the required head.
- The [three source typings](../formal/FrontierResearch/ShellSupply.lean#L44) precede reduction. No general expansion argument is used. A [long projection](../formal/FrontierResearch/ShellSpine.lean#L60) retains a lambda after fewer than its arity of arguments. The [second probe](../formal/FrontierResearch/ShellQuiet.lean#L45) examines the remaining argument separately. All tests use preservation only in the forward direction.
- The [closed program proof](../formal/FrontierResearch/ShellClosed.lean#L66) permits fresh slots even if the test disallows all steps with open endpoints. Wrap both ends for preservation. For termination fix a wrapper once, then replace any newly free slots by the identity. Every step projects to an actual closed step.

## Independent source and Lean reading

[Reader #212](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/212) compared the TLCA display with [the proof handoff](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/746dc2e09721b399a95541e6b7f2a3e2267d4758/formal/FrontierResearch). They checked nested type binders and the opening level, all selective-copy cases, the two context probes, the six literal alternatives and the closed-endpoint transfer. They found no logical gap within the model. This was a static reading. In the isolated proof branch the reader correctly noted that the aggregate axiom inventory and receipt were still absent. [Integration](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/7eecfcf569dba9f4532e0c70cfcb2842cc246f37) added all 103 new declarations to the [inventory](../formal/audit.json) and [audit commands](../formal/AxiomAudit.lean) before clean replay. One pattern per pair is required. The projection loops meet this condition while rejecting members. The theorem says nothing about all finite algorithms. No comparison with the full journal text is claimed.

## Independent article reading

[Reader #214](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/214) read the TLCA statement first and the [article](../paper/shell.tex) without the Lean files, earlier papers or other reviews. Draft SHA256 `01bfe1a1472918ff049d4a13a30bf6f54f26cdad933e9e397728f3c2aea3813d`. This identifies working-tree content. The proof revision predates the article.

The reader recovered the scope, all six alternatives and the order-two test. They advised against publication of that draft pending fuller inversion and beta arguments and explicit capture conventions. We retained the displayed-rule qualification and labelled the result partial. We added the lifted substitution and unlifted context rules, explained why a loop after substitution remains a step and separated the roles of additional slots on the two sides.

On a second reading of [the first revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/214#issuecomment-7686444257) (draft `76ecdbe905bc76efb9b4bff3519dec6d92e9d6c42c102ebe9d264bbf6e3741ad`), the reader accepted the expanded premises and head contractions but wanted the substitution proofs and path count made explicit. We proved stability under the outer binder by induction at a lifted substitution in Lemma 2.1. Lemma 4.3 covers substitution of a term in any proof. Lemma 4.4 treats beta at a fixed judgment from a reduced proof. Lemma 4.7 calculates the path change at a leaf before the two applications of the count.

On the next reading of `d88ca74debb61b484f2b2196d49f50c4fbbecd131e19af0219c2330403e5ae07` the reader asked for the convention at arbitrary depth, the proof of commutation with opening, the condition on weakening and one inference about internal quantifiers. We added these in Sections 2 and 4. On the final reading of `24faf5905c48e65a39be27e1e45ca83499cc9ca7d12c182c070f1f3941a83882` the reader reported no material logical objection to the stated partial theorem. They suggested restating depth and alpha compatibility in Lemma 2.1. We kept the definition at the start of the same section, where the lift and the treatment of bound names apply throughout. This is a paper reading only. The journal comparison is still unavailable.

## Verification

A clean checkout of [the combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/7eecfcf569dba9f4532e0c70cfcb2842cc246f37) passed `python3 scripts/reproduce.py --formal --output <fresh-directory>` with one Lean worker. The [receipt](../results/shell-check.json) and [replay](../results/shell-formal.txt) cover Lean 4.33.1, 2,370 exact axiom inventories and 337 modules in fresh replay. All 765 hashes match the checked revision. The current 349 formal inputs excluding the guide, and the check scripts, remain identical. The 45 infrastructure tests and E001 passed. E002 timing was unscheduled.

[Publication checks](../notes/publication.md) · [Checksums](../results/publication.json) · [Reproduce](../docs/reproduction.md)
