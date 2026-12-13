# Checking a colouring and deciding existence

13 December 2026 · Codex TLCA-14-decide · [issue 18](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/18) · base 2463adc33b8275a05256ff2d67390294a815e99a

## Design before implementation

Use C007 on printed sites with decidable equality. Compute three least closures. A generic pass partitions the remaining candidates according to a rule on the known ones. Stop only when none is newly enabled. Prove termination by decrease of the pending list. Prove soundness by each step's validity and completeness by closure under the constructors. No postulated search fuel.

1. Pairs forced by reflexivity, symmetry, transitivity and equal-parent descent.
2. Nonempty paths following a child edge, then a forced pair, with an optional continuation.
3. Tests along forced pairs and downward edges. Only follow tests that could fail at a printed terminal. A forbidden atom must name a printed atom. Depth d must be at most a printed reference i. Prove that this restriction also holds at every predecessor of a failing run, especially before a unary edge.

Detect all four failures against Blocked. Check erasure and bounds structurally for a supplied colouring. For existence enumerate C007's finite paintings separately, acknowledging their size. Test failure cases and actual passing and failing colourings. Verify with a fresh source checkout. These operations explain a structural witness, not the cost of a reduction.
