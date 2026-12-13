# Research state

13 December 2026 · [Question](research/problem.md) · [Operational paper](output/pdf/operations.pdf) · [Structural paper](output/pdf/walks.pdf) · [Proof snapshot](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/412988f545bdecbb88ed9699b968a7938da5fb18)

## Active question

The [operational characterization](research/approaches/A007.md) remains open here. The unresolved case is the interaction of several uses of an input at a general head redex with a pending argument list. [Issue 13](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/13) tracks this investigation.

- [C008](research/claims/C008.md) proves composition laws and excludes tests that see only addresses and terminal terms.
- [C009](research/claims/C009.md) reads the least order from two lambda counts when D A stops after two root steps. It also settles this use of every normal abstraction at order two.
- [C013](research/claims/C013.md) gives an obstruction for arbitrary k-argument calls returned under k lambdas. For eta expansions it gives the exact order and reduction length, including all maximal paths.
- [C014](research/claims/C014.md) proves that every strong reduct preserves membership and that a direct one-use step is reversible in every context.
- [C015](research/claims/C015.md) shows why an arbitrary single use can still cost unboundedly many orders. See the [two-page note](output/pdf/single.pdf) and [independent review](reviews/contractions.md).

## Structural milestone

[C007](research/claims/C007.md) characterizes all terms by finite colouring and four forbidden walks. The colours retain traces of quantifier actions. [C010](research/claims/C010.md) adds a total verified Lean checker, [C011](research/claims/C011.md) tightens both bounds and [C012](research/claims/C012.md) removes free-name distinctions for positive orders. The order-two nine-list argument remains an ordinary proof. No efficiency claim about the reference implementation follows.

[Clean checkout](results/step-check.json) · [374 exact audits and fresh kernel replay](results/step-formal.txt) · [Operational review](reviews/operations.md) · [Checker review](reviews/checker.md)

## How the work changed

- [C001](research/claims/C001.md) refutes the printed order-one converse with an ordinary redex. [C003](research/claims/C003.md) settles the two low orders under the displayed rules. [Source limits](sources/README.md) apply to comparison with the 1994 journal article.
- [C002](research/claims/C002.md) and [C004](research/claims/C004.md) reduce inference to diagrams and forced identifications. [C005](research/claims/C005.md) gives unbounded finite tables. The earlier assessment that these answered the substantive question was too strong. See the [original objection](reviews/paper.md) and [table review](reviews/tables.md).
- [C006](research/claims/C006.md) resolves [Q001](research/questions/Q001.md). Sharing an m-argument first projection in any nontrivial application tree costs exactly m+1. [C007 checks this family](formal/FrontierResearch/Controls.lean#L48) independently of any finite search for examples.
- [A006](research/approaches/A006.md) removes both the unbounded tables and the freedom to propose an auxiliary graph. The test still uses deterministic finite sites at term positions.

## Scope and ownership

The source comparison is limited to available evidence. We claim neither priority nor community endorsement. A separate research question is whether the same levels have a simple interpretation by untyped reduction alone. The normal form of a term cannot suffice.

See [issue 10](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/10), [review 11](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/11) and [experiment 12](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/12) for commit pins, integration and file releases. The [index](research/INDEX.md) is generated from the registry.
