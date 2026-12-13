# Review of the joint input obstruction

13 December 2026 · [Issue 38](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/38). Independent read-only Codex reviews of [a01e50e](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/a01e50ed7388eb8035766b4e046ab78a5084120b), summarized by the integrator. These are internal checks.

## Integration

The component branch left out the aggregate imports and the central audit as planned. The [integrated proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/d698eaa6ced9fa1429285f28a6e112869558df82) includes both. The integrator checked the earlier modules on which it relies, the identities of the four applications and the exact two thresholds. The [clean run](../results/joint-check.json) passed 45 infrastructure tests and E001. The [kernel log](../results/joint-formal.txt) reports 499 exact audits and fresh replay across 58 proof modules. The appendix followed that source snapshot.

## Ordinary first reading

The first reader reconstructed the locked domain, the common input, all four ordinary typings and the contradiction. They requested explicit coverage of nested quantifiers, atom shadowing and one shared environment. In the [appendix](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/7cdc63be5e69ca6d84defa48c37153d9cece9a23/output/pdf/observation.pdf#page=5) we follow domains through **all** quantifiers. The initial leaf in the induction is free, so no internal binder binds that atom. Renaming avoids capture. In Lean the definition of [tip](../formal/FrontierResearch/Uniform.lean#L13) distinguishes free atoms and bound indices even when their printed numbers coincide. Generalization closes only free atoms. The proof uses the same context throughout.

Two qualifications to the first reading matter.

1. The reader inferred that D I and D Vₘ fail at one from the mere presence of redexes, following the TLCA prose. That inference fails under the displayed rule. I I already has order zero, as [C001](../research/claims/C001.md) shows. The actual lower bounds use projection rigidity and the argument for duplicating an abstraction in [Composition](../formal/FrontierResearch/Composition.lean#L78). The example concerns D applied to each input. D alone works at one.
2. The reader asked whether the low-arity part of the law depends on the independent test below n. That test suffices there, but the proof has a direct route. Once we have one common A, [Joint.build](../formal/FrontierResearch/Joint.lean#L91) constructs the test at **any** positive arity when n ≥ 2. No converse for a smaller arity is assumed.

## Source and formal readback

A separate reader matched the level test, freshness and substitution to the [TLCA display](https://tlca.di.unito.it/opltlca/opltlcasu21.html). Raw generalization allows vacuous and over-level binders. Only the normalized proof restricts itself to live binders, after [pruning](../formal/FrontierResearch/Normalize.lean#L117). This is essential when reopening the proof of the constant with the atom generalized in the identity proof.

The reader checked the two distinct roles of types in the extraction. The first domain of the projection stays fixed, so replacing the first input at the active call is sound. The type supplied to the receiver is the result of that call after trailing inputs and any further rules. The common-type argument retains that type, pruning all three derivations together. It need not be the original type of the projection. The reader confirmed necessity at 1 ≤ n ≤ m, both directions at 2 ≤ n ≤ m, the separate law at n > m, and the hypotheses on open terms.

They checked m = 1 and 2, with thresholds two and three. The four isolated applications belong at zero. Ordinary beta need not realize every choice inside the original program. This does not prove completeness for a larger dynamics or a priority claim.
