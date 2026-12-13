# Research state

13 December 2026 · [Question](research/problem.md) · [Paper](output/pdf/walks.pdf) · [Proof snapshot](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/2cb22ff2dad2f77ec160deb66535042070da47f9)

## Active question

The [operational characterization](research/approaches/A007.md) is open here. C007 remains a structural milestone. [C008](research/claims/C008.md) separates indistinguishable address traces and proves open-term composition laws. [C009](research/claims/C009.md) determines the order from two arities when duplication by self-application stops in two root steps. At order two it settles that use of every normal abstraction. The [combined check](results/ops-check.json) covers 258 audited declarations and [kernel replay](results/ops-formal.txt).

The unresolved case is the interaction of multiple uses in an arbitrary head redex with pending arguments. [Issue 13](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/13) tracks this investigation. [Issue 18](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/18) covers the separate verified checker. See the [operational review](reviews/traces.md) for scope.

## Structural result

[C007](research/claims/C007.md) gives a structural answer to the displayed TLCA problem. For any fixed order there is a fixed finite alphabet on term nodes. The test checks for clashes, cycles, forbidden marks and out-of-scope references after matching along the coloured term. [Membership and exclusion](formal/FrontierResearch/Support.lean#L75-L87) apply to every open or closed term. No bound on type or replacement size is assumed.

The [reviews](reviews/walks.md) explain the distinction between a bounded structural colouring and a description purely by beta reduction. The colours retain traces of where quantifier rules act. The paper proves the cost bound and the [order-two specialization](notes/order-two.md) separately. The formal claim does not include a verified executable decider. The [clean checkout](results/walks-check.json) passed infrastructure checks, [E001](results/order-two.txt), 194 exact axiom checks and [kernel replay](results/walks-formal.txt).

## How the work changed

- [C001](research/claims/C001.md) refutes the printed order-one converse with an ordinary redex. [C003](research/claims/C003.md) settles the two low orders under the displayed rules. [Source limits](sources/README.md) apply to comparison with the 1994 journal article.
- [C002](research/claims/C002.md) and [C004](research/claims/C004.md) reduce inference to diagrams and forced identifications. [C005](research/claims/C005.md) gives unbounded finite tables. The earlier assessment that these answered the substantive question was too strong. See the [original objection](reviews/paper.md) and [table review](reviews/tables.md).
- [C006](research/claims/C006.md) resolves [Q001](research/questions/Q001.md). Sharing an m-argument first projection in any nontrivial application tree costs exactly m+1. [C007 checks this family](formal/FrontierResearch/Controls.lean#L48) independently of any finite search for examples.
- [A006](research/approaches/A006.md) removes both the unbounded tables and the freedom to propose an auxiliary graph. The test still uses deterministic finite sites at term positions.

## Scope and ownership

The source comparison is limited to available evidence. We claim neither priority nor community endorsement. A separate research question is whether the same levels have a simple interpretation by untyped reduction alone. The normal form of a term cannot suffice.

See [issue 10](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/10), [review 11](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/11) and [experiment 12](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/12) for commit pins, integration and file releases. The [index](research/INDEX.md) is generated from the registry.
