# Independent checks of the stopping rule

13 December 2026 · [C028](../research/claims/C028.md) · [Reviewed Lean tree](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/1bd46dd90df9694f449bdfd93158d9a32de0ed56) · [Exact audit revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/28df5d084b8bc3a2c48a91c0caea91caf5a2f915)

These are separate internal Codex reviews. The implementers did not serve as either reader. The [source limits](../sources/README.md) still apply. Neither review establishes priority or external acceptance.

## Paper before Lean

The [first reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/74) read the TLCA display, the four-page draft and the companion contact paper without looking at Lean. The reconstruction used the trimmed initial plan, the leaf count for the leading block, a common set of shallow arrow weights and the charge decrease after at most N jobs. The initial verdict withheld acceptance on three grounds. The reader withdrew all three after revisiting the exact hypotheses. The revised [paper](../output/pdf/cutoff.pdf) makes each point explicit.

1. **Omitted replay endpoints.** A replay substituting a weight-48 arrow for both leaves of a weight-48 arrow can give a destination of weight 2304. Cutting again with just 48 marked would destroy its root. This is a real counterexample to repeated clipping. We only cut after the last job and before the first contact. No replay has appeared. Subsequent replies decrease total charge and may introduce new weights.
2. **The spare name.** Its number need only exceed the current keys and probe names. The cut can identify hidden free atoms. Bound indices are separate, and the depth of each visible name can only fall. Before later allocations the existing proof moves all hidden atoms above the next block. No assumption of global freshness is required.
3. **A send with a token or star.** Such a post alone costs zero. Sending it still costs four times the endpoint sum, at least eight. Removing that transmission gives a strict decrease even if the new post costs nothing.

The paper also specifies that the occurrence in the opening lemma denotes the bound slot. Identifying a general free name with the spare atom could change its level. The lemma makes no such assertion for invisible free names.

## Lean against the source

The [second reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/76) inspected the displayed problem, the [typing rules](../formal/FrontierResearch/Syntax.lean#L66), the driver, the cutoff proof and its dependencies at the reviewed revision. The reader found no blocking defect.

- The elimination level belongs to the variable in the quantified body. Absence gives zero. Both children count. Quantifiers change the index without increasing the level. The replacement is unrestricted apart from scope. This covers n ≥ 1 and the ordinary order-one redex, retaining the documented conflict with the printed converse.
- The shared [initial plan](../formal/FrontierResearch/ContactExact.lean#L60) preserves the earlier game entry points. Restricting to readable slots still permits open terms with unused slots, including the example at index seven.
- The reader checked both sides of the opening lemma, trim repair and the count of protected weights. The charge gives the factor 16N. The extra unit handles inspection at the final address. [Both recursions](../formal/FrontierResearch/ContactCutoff.lean#L17) have finite domains of attempts or decreasing budgets, including on rejection. There is no dependency on the colouring theorem.
- The reader distinguished the two computed cut tests from independent semantic models. The erased-loop case uses an independent typing exclusion. The result concerns this schedule and the displayed system. It proves neither unrestricted play termination nor a test based only on ordinary beta steps.

## Integration checks

- The integrator rechecked the exported types, including implicit quantifiers over every term and every k at or above the cutoff. [The definition](../formal/FrontierResearch/Syntax.lean#L75) is existential over a finite context and a result. Bound index scope permits free type atoms. The [displayed rule](../research/problem.md) tests the level in the body.
- The [isolation check](../notes/cutoff.md) compared a build of the program from nine modules with a build of the proof from 55. The former cannot refer to the typing predicate. The latter cannot call the graph or colouring checker. The whole aggregate separately checks the control theorems and earlier milestones.
- The [proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/28df5d084b8bc3a2c48a91c0caea91caf5a2f915) passed 45 infrastructure tests, the registered order-two experiment, 1,021 exact axiom comparisons, replay of 122 modules and fresh kernel replay. The two kernel checks use the same Lean implementation. No experiment establishes completeness.
- The integrator checked rendered PDF pages, the revision and declaration name behind each Lean link in the new paper, and agreement of all proof and script hashes with the [receipt](../results/cutoff-check.json). The earlier operational paper still states the original existence theorem. Its opening now links to the stopping proof.
