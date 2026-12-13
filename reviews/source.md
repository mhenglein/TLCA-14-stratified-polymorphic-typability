# Source and proof review

13 December 2026 · Independent AI reader with no inherited argument · [proof snapshot](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/29b7dbe5b8547578abc7a8c2843714d78ef0cbf5)

The reader checked the [TLCA HTML](https://tlca.di.unito.it/opltlca/opltlcasu21.html) against the recorded hash and the [printable problem](https://tlca.di.unito.it/opltlca/problem14.pdf). The test is on the quantified body. Absence takes precedence. Both premise and conclusion use the same n. The reader found no counterexample for the displayed rule. This was a read-only definition and proof review, separate from the kernel run. The journal text was not verified.

- [Syntax](../formal/FrontierResearch/Syntax.lean), lines 33-76. Shadowing, locally closed replacement, generalization freshness, scope of contexts and bound match the displayed conventions.
- [Mask](../formal/FrontierResearch/Mask.lean), lines 72-123. Opening and closing handle nested binders, vacuity and fork counts.
- [Criterion](../formal/FrontierResearch/Criterion.lean), lines 36-130. Both translations inspected.
- [Low](../formal/FrontierResearch/Low.lean), lines 90-98 and examples. The reader confirmed the shape equivalence and strictOne and strictTwo controls, and identified the conflict between C001 and the page's converse at one.
- [Closure](../formal/FrontierResearch/Closure.lean), lines 103-123. Both implications and forced identification checked, including the four graph controls.

## Objections and disposition

The reader distinguished arbitrary names in Lean from fresh ports on paper. Page 3 labels the splitting argument as mathematical. The quotient and pullback are formal. Although the carrier can be infinite, only finitely many ports occur in each drawing. Page 2 now states that qualification. Page 4 specifies that only unused universal quantifiers are deleted. The deletion argument is outside Lean. The reader noted the absence of a dedicated vacuous-generalization fixture. The general push lemma covers this case. As a direct check take I at a → a, push with fresh b and a single skip, then pop with a single skip at cost zero. The colour test passes and no reference escapes.

The structural statement has unbounded marking size. No decision procedure or priority conclusion follows. This review is not external peer review.
