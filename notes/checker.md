# Checking a colouring and deciding existence

13 December 2026 · Codex TLCA-14-decide · [issue 18](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/18) · base 2463adc33b8275a05256ff2d67390294a815e99a

## Design before implementation

Use C007 on printed sites with decidable equality. Compute three least closures. A generic pass partitions the remaining candidates according to a rule on the known ones. Stop only when none is newly enabled. Prove termination by decrease of the pending list. Prove soundness by each step's validity and completeness by closure under the constructors. No postulated search fuel.

1. Pairs forced by reflexivity, symmetry, transitivity and equal-parent descent.
2. Nonempty paths following a child edge, then a forced pair, with an optional continuation.
3. Tests along forced pairs and downward edges. Only follow tests that could fail at a printed terminal. A forbidden atom must name a printed atom. Depth d must be at most a printed reference i. Prove that this restriction also holds at every predecessor of a failing run, especially before a unary edge.

Detect all four failures against Blocked. Check erasure and bounds structurally for a supplied colouring. For existence enumerate C007's finite paintings separately, acknowledging their size. Test failure cases and actual passing and failing colourings. Verify with a fresh source checkout. These operations explain a structural witness, not the cost of a reduction.

## Result

[decideOrderIff](../formal/FrontierResearch/Decide.lean) proves that the Boolean answer agrees with typability for every order and term. A proposed colouring can instead be checked by verify. Its rejection only excludes that witness. In particular D I at order two fails unmarked but passes with the joint left and right paths on the argument and on the function use of the bound variable.

[fill](../formal/FrontierResearch/Saturate.lean) adds every newly enabled row and removes those rows from the pending list. Each recursive call removes at least one. Soundness is preserved, and on termination the known list is closed. Induction on the original constructors yields completeness for [matching](../formal/FrontierResearch/Matching.lean), [nonempty descent](../formal/FrontierResearch/Reach.lean) and [relevant tests](../formal/FrontierResearch/Tests.lean). A terminal reference i admits only tests 0 through i that could fail. A failing unary successor had a smaller depth, also relevant at the same terminal. This proves that no rejected case is lost by restricting the tests. The graph implementation may use space proportional to a literal index i. It is intended for links produced by the colouring construction.

[Conflict](../formal/FrontierResearch/Conflict.lean) checks the four obstructions. Numbering sites by their first occurrence has a left inverse on the finite carrier. It preserves models and hence both answers. No equality test on type witnesses is required.

## Running the examples

With the pinned toolchain, from the formal directory run `lake exe check-colours`. The [program](../formal/CheckExamples.lean) checks six graph cases and term probes, including a genuine negative decision at zero and two different witnesses for D I. No example result is used by the proof. The first interpreter run was interrupted after repeated recomputation of matching inside comparisons. After binding intermediate tables outside the loops and numbering sites, the interpreted probes passed but remained slow. The executable avoids interpreter overhead.

This is a total reference algorithm. It first tries the unmarked term and then enumerates the entire finite product in the worst case. A single check is distinct from enumeration. No practical time bound on exhaustive search is claimed. A resource limit is never grounds for rejection.
