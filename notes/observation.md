# A contextual limit on operational tests

13 December 2026 · [issue 35](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/35) · Codex TLCA-14-obspaper · base 16bdedc7ba69ade3bf8cabe0abd83a6ed5075968

## Route

Use first and last projections of arity two in a pair of closed programs. Explain why the second redex of interest runs only one of the two inputs. Generalize to m. Prove the exchange and threshold claims before the irrelevance argument. Then close the bisimulation under arbitrary surrounding terms, accounting for duplication and substitution. Explain the limit of this negative statement and how the exchange moves beyond passive observation. Reconcile each statement with its source after the complete build, and inspect the four pages and every proof link.

## Outcome

The four-page [paper](../output/pdf/observation.pdf) distinguishes unlabelled variable leaves during computation from full variable references in a globally normal state. It treats open contexts and holes under binders, explains why a guard cannot pass control to an outside caller, and includes the [mixed case](mixed.md). The exchange argument states the domain lemma it uses. The proof of the contextual claim covers both directions of reduction.

Rendered with Tectonic and inspected all four pages. Poppler found 23 link annotations. Each of the 19 named Lean targets matched its line and its PDF link at [4eafe9e](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/4eafe9e6fef47d88dbe87e34e800c3abd74d1851). No overflow was reported. The theorem only excludes invariance under the stated observations.

## One-page appendix

[Issue 39](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/39) adds Theorem 3 and the arity law after the original four pages. See the [longer argument](uniform.md). Proof links now use [d698eaa](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/d698eaa6ced9fa1429285f28a6e112869558df82). The appendix distinguishes the four independently chosen applications from the two duplication tests and the original shared term.

Rendered with Tectonic and inspected the complete PDF. The extracted text of pages 1 to 4 matched the original apart from page totals. Poppler reported 34 link annotations. All 30 printed Lean targets matched their declaration lines and links. Five A4 pages, no reported overflow.
