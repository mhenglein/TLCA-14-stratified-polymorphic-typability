# Review of sharing an input

15 December 2026 · [#271](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/271) · [A038](../research/approaches/A038.md) · [Proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/aa4e95192b47fb68c18833cfbc3ae1b1242cfa25) · [Article](../output/pdf/overlay.pdf) · [LaTeX](../paper/overlay.tex)

## First challenge

An independent read-only assessment of the proposed gate found that a term encoding a common result alone would give no direct test. Two applications can agree on their output while requiring different domains. We retained the fixed-interface statement as a lemma. We tested the reverse implication by making the variation of the input domain carry an arbitrary term, then extracted the graph criterion only in the fixed-domain case.

## Independent source review

A separate read-only reader compared the [TLCA page](https://tlca.di.unito.it/opltlca/opltlcasu21.html), [problem](../research/problem.md), [typing rules](../formal/FrontierResearch/Syntax.lean) and the nine Overlay modules. The reader checked both arrow branches in the level, quantifier scope, unused variables, and existential finite environments. The two integer ranges meet with no gap. An erased operand still needs its own proof. A path list is inhabited, the outer split needs a designated slot, and an empty row still needs its own typing. The reader confirmed both directions of the fixed-interface, tree, path, graph and joint-pair results. No circular proof or gap was found by inspection. This review used the displayed system. It did not independently verify the full journal article.

The reader emphasized that `distribute` is one-way. The graph theorem requires a finite preparation, a tree, a path expansion, a successful compilation and the supplier bounds. The walk theorem has its own edge and common-arity conditions. No proof supplies these hypotheses for arbitrary terms.

## Independent paper reading

A fresh reader started from the TLCA page and article. The reader reconstructed the argument as a restricted tree and projection criterion plus a failure of distribution in one application position. The shared domain explains the successful expansion. Equal separate outputs do not guarantee one domain at the fixed receiver. No counterexample to these scoped results emerged. After opening Lean the reader matched the trimmed meet, abstraction and application laws, arbitrary supplier flattening, expansion with locked slots, signed walk example, fixed receiver and separate empty-environment answer.

The reader requested explicit partial status, the quantifier on H, the long-supplier premise, a statement about leading quantifiers, a conditional corollary for the compilation rules and a direct link for the receiver translation. We incorporated each request, distinguished the source discrepancy from an intended convention, and checked the revised text against the same declarations. H is an arbitrary function term in one application. It does not range over all contexts. The path lemma needs the supplier reductions. The compilation hypothesis enters only at the second graph endpoint.

**Disagreement resolved.** The reader read the right fold as left-to-right call order. Prepending an entry instead appends it to the end of the application spine. We preserved the paper's reverse order and made it explicit for two entries. The following independent definitional check passed with Lean 4.33.1.

```lean
import FrontierResearch.OverlayTree
open FrontierResearch FrontierResearch.Overlay
example (a b : Term) :
    row [a,b] = Term.lam (.app (.app (.var 0) b.shift) a.shift) := rfl
```

## Scope and checks

The integrator compared the four claims and paper against the actual quantifiers. For arbitrary suppliers only flattening is unconditional. The fixed receiver uses the earlier nonempty-list translation on a pair and two singleton instances. Both separate outputs work in one empty environment, a stronger control than individual membership. The negative example refutes this converse only. No all-term solution, complexity separation or priority claim follows.

- [C130](../research/claims/C130.md) and [C131](../research/claims/C131.md) concern contextual equality and membership respectively.
- [C132](../research/claims/C132.md) compares the original term to the graph. Changing the endpoint of one edge flips the worked verdict. The older C124 false negative persists if a compilation guard is weakened.
- [C133](../research/claims/C133.md) separates the joint call from its distributed form with the identity and self-application controls.
- [Clean reproduction](../results/overlay-check.json) passed 81 tests, four E001 cases, 3,287 exact axiom declarations and [kernel replay](../results/overlay-formal.txt) for 538 modules, including the fresh run. The proof adds 66 audited theorems. E002 timing was not scheduled. The same six standalone Lean programs and the recommended size of STATE.md remain advisory warnings.
- The [dependency check](../notes/overlay-dependencies.md) found no references into the contact or colouring modules from the seven specified declarations. [Publication checks](../notes/publication.md#when-can-two-calls-share-an-input) cover the separate clean source build. The reviews are independent Codex readings, with the source checks, kernel results and publication tests reported separately.
